module Dpll where

import Data.List
import Control.Monad.ST
import Control.Monad

import qualified Data.Vector.Unboxed as VU
import qualified Data.Vector.Unboxed.Mutable as VUM
import qualified Data.Vector.Strict as V

import qualified GrowVec


-- literal's index into the occurrences vector
litIndex :: Int -> Int
litIndex lit = if lit > 0 then 2 * lit else 2 * (-lit) + 1


buildDpllFormula :: Int -> [[Int]] -> (V.Vector (VU.Vector Int), V.Vector (VU.Vector Int))
buildDpllFormula nVars formula = (clauses, occurrences)
  where
    -- The counters count each occurrence, so a repeated literal would be
    -- counted twice.
    clauseLists = map nub formula
    clauses = V.fromList (map VU.fromList clauseLists)
    occurrences = V.map VU.fromList occurrenceLists
    occurrenceLists = V.accumulate (flip (:)) (V.replicate (nVars * 2 + 2) []) pairs
    pairs = V.fromList [(litIndex lit, clauseIdx) | (clauseIdx, clause) <- zip [0 ..] clauseLists, lit <- clause]

dpll :: Int -> [[Int]] -> Maybe [Int]
dpll nVars formula
  | any null formula = Nothing
  | otherwise = runST $ do
      let !(clauses, occurrences) = buildDpllFormula nVars formula
      -- variable -> -1, 0, 1. length is + 1 because variables start at 1, the
      -- 0 index goes unused.
      assignment <- VUM.replicate (nVars + 1) (0::Int)
      trueCount <- VUM.replicate (V.length clauses) (0::Int)
      falseCount <- VUM.replicate (V.length clauses) (0::Int)
      -- Up to one literal per clause, because several clauses can make the same
      -- literal unit before it's assigned, plus 1 for the decision.
      queue <- GrowVec.new (V.length clauses + 1)
      trail <- GrowVec.new nVars

      let literalValue l = do
            sign <- VUM.read assignment (abs l)
            return $ signum l * sign
          {-# INLINE literalValue #-}

          assign lit = do
            value <- literalValue lit
            case value of
              1 -> return True  -- already true
              -1 -> return False  -- already false, conflict
              _ -> do
                    VUM.write assignment (abs lit) $ signum lit
                    GrowVec.push trail lit
                    VU.forM_ (occurrences V.! litIndex lit) $ \c -> do
                      VUM.modify trueCount (+1) c
                    -- visit every clause even after a conflict, because
                    -- unassign will decrement them all
                    VU.foldM (\ok c -> (ok &&) <$> falsify c) True (occurrences V.! litIndex (negate lit))

          falsify c = do
            VUM.modify falseCount (+1) c
            false <- VUM.read falseCount c
            true <- VUM.read trueCount c
            let size = VU.length (clauses V.! c)
            if true > 0 || false < size - 1 then return True
            else if false == size then return False
            else queueUnassigned c >> return True

          queueUnassigned c = do
            let clause = clauses V.! c
                go i
                  | i == VU.length clause = error "a unit clause must have exactly one unassigned literal"
                  | otherwise = do
                      let lit = VU.unsafeIndex clause i
                      val <- literalValue lit
                      if val == 0 then return lit else go (i + 1)
            unassigned <- go 0
            GrowVec.push queue unassigned

          propagate = do
            pending <- GrowVec.pop queue
            case pending of
                Just lit -> do
                  ok <- assign lit
                  if ok then
                    propagate
                  else do
                    GrowVec.clear queue
                    return False
                Nothing -> return True

          undoTo mark = do
            h <- GrowVec.height trail
            when (h > mark) $ do
              popped <- GrowVec.pop trail
              case popped of
                Just lit -> unassign lit >> undoTo mark
                Nothing -> error "the trail is shorter than the mark"

          unassign lit = do
            VUM.write assignment (abs lit) 0
            VU.forM_ (occurrences V.! litIndex lit) $ \clausIdx -> do
              VUM.modify trueCount (subtract 1) clausIdx
            VU.forM_ (occurrences V.! litIndex (-lit)) $ \clausIdx -> do
              VUM.modify falseCount (subtract 1) clausIdx

          search = do
            ok <- propagate
            if Prelude.not ok then return False else do
                nextBranch <- chooseNextBranch 1
                case nextBranch of
                  Nothing -> return True
                  Just v -> tryLiteral v `orM` tryLiteral (negate v)

          tryLiteral lit = do
            mark <- GrowVec.height trail
            GrowVec.push queue lit
            found <- search
            unless found (undoTo mark)
            return found

          chooseNextBranch v
              | v > nVars = return Nothing
              | otherwise = do
                  assignmentVal <- literalValue v
                  if assignmentVal == 0
                     then return $ Just v
                     else chooseNextBranch (v + 1)

      forM_ clauses $ \clause -> do
        when (VU.length clause == 1) $ do
          GrowVec.push queue (VU.unsafeIndex clause 0)

      ok <- search
      if ok
        then do
          satisfying <- GrowVec.toList trail
          return $ Just satisfying
        else
          return Nothing


orM :: Monad m => m Bool -> m Bool -> m Bool
orM a b = a >>= \found -> if found then return True else b
