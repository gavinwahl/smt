{-# LANGUAGE RecordWildCards, TemplateHaskell #-}
{-# OPTIONS_GHC -fplugin=Test.Inspection.Plugin #-}
module Cdcl where

import Data.List (nub)
import Control.Monad.ST
import Data.STRef
import Control.Monad
import Data.Primitive.PrimVar
import Control.Monad.Primitive
import qualified Data.IntSet as IS
import Data.Maybe
import Test.Inspection

import qualified Data.Vector.Unboxed as VU
import qualified Data.Vector.Unboxed.Mutable as VUM
import qualified Data.Vector.Strict as V

import qualified GrowVec

data ClauseDB s = ClauseDB
  { literals :: GrowVec.GrowVec s Int
  , starts :: GrowVec.GrowVec s Int
  }

buildClauseDb :: (PrimMonad m) => [[Int]] -> m (ClauseDB (PrimState m))
buildClauseDb formula = do
    literals <- GrowVec.fromVec literalVec
    starts <- GrowVec.fromVec $ VU.fromList startList
    return ClauseDB { .. }
  where
    -- The counters count each occurrence, so a repeated literal would be
    -- counted twice.
    clauseVecs = map (VU.fromList . nub) formula
    literalVec = VU.concat clauseVecs
    startList = scanl (\x c -> x + VU.length c) 0 clauseVecs

{-# INLINE getClauseCount #-}
getClauseCount :: (PrimMonad m) => ClauseDB (PrimState m) -> m Int
getClauseCount db = subtract 1 <$> GrowVec.height (starts db)

{-# INLINE clauseAt #-}
clauseAt :: (PrimMonad m) => ClauseDB (PrimState m) -> Int -> m (VU.Vector Int)
clauseAt db idx = do
  start <- GrowVec.read (starts db) idx
  end <- GrowVec.read (starts db) (idx + 1)
  VU.unsafeFreeze =<< GrowVec.slice start (end - start) (literals db)

{-# INLINE clauseSize #-}
clauseSize :: (PrimMonad m) => ClauseDB (PrimState m) -> Int -> m Int
clauseSize db idx = do
  start <- GrowVec.read (starts db) idx
  end <- GrowVec.read (starts db) (idx + 1)
  return $ end - start

addClause :: (PrimMonad m) => ClauseDB (PrimState m) -> [Int] -> m Int
addClause db@ClauseDB { literals, starts } clause = do
  forM_ clause $ GrowVec.push literals
  count <- getClauseCount db
  end <- GrowVec.read starts count
  GrowVec.push starts (end + length clause)
  return count

buildOccurrences :: (PrimMonad m) => Int -> ClauseDB (PrimState m) -> m (V.Vector (GrowVec.GrowVec (PrimState m) Int))
buildOccurrences nVars db = do
  n <- getClauseCount db
  occurrences <- V.replicateM (maxLitIndex nVars) (GrowVec.new @_ @Int 3)
  forM_ [0..n-1] $ \c -> do
    clause <- clauseAt db c
    VU.forM_ clause $ \lit -> do
      GrowVec.push (occurrences V.! litIndex lit) c
  return occurrences

-- literal's index into the occurrences vector
litIndex :: Lit -> Int
litIndex lit = if lit > 0 then 2 * lit else 2 * (-lit) + 1

maxLitIndex :: Int -> Int
maxLitIndex nVars = nVars * 2 + 2 -- since litIndex multiplies by 2, the first two slots go unused

type Lit = Int
type Var = Int
type ClauseIdx = Int
type Clause = VU.Vector Int
type Level = Int

cdcl :: Int -> [[Int]] -> Maybe [Int]
cdcl nVars formula = runST $ cdclCore nVars formula False (const $ return ())

cdclRup :: Int -> [[Int]] -> ([[Int]], Maybe [Int])
cdclRup nVars formula = runST $ do
  rupCollector <- newSTRef []
  let emitRup clause = modifySTRef' rupCollector (clause:)
  model <- cdclCore nVars formula True emitRup
  rup <- readSTRef rupCollector
  return (reverse rup, model)


{-# INLINE cdclCore #-}
cdclCore :: Int -> [[Int]] -> Bool -> ([Int] -> ST s ()) -> ST s (Maybe [Int])
cdclCore nVars formula debug emitRup
  | any null formula = emitRup [] >> return Nothing
  | otherwise = do
      db <- buildClauseDb formula
      (occurrences :: V.Vector (GrowVec.GrowVec s Int)) <- buildOccurrences nVars db
      -- variable -> -1, 0, 1. length is + 1 because variables start at 1, the
      -- 0 index goes unused.
      nClauses <- getClauseCount db
      assignment <- VUM.replicate (nVars + 1) (0::Int)
      trueCount <- GrowVec.replicate nClauses (0::Int)
      falseCount <- GrowVec.replicate nClauses (0::Int)
      varLevel <- VUM.replicate (nVars + 1) (0::Int)
      varReason <- VUM.replicate (nVars + 1) (0::Int)
      (queue :: GrowVec.GrowVec s (Lit, ClauseIdx))  <- GrowVec.new nClauses
      currentLevel <- newPrimVar (0::Int)
      (trail :: GrowVec.GrowVec s Int) <- GrowVec.new nVars
      (stack :: GrowVec.GrowVec s Int) <- GrowVec.new 10
      activity <- VUM.replicate (nVars + 1) (0::Double)
      (inc :: PrimVar s Double) <- newPrimVar 1

      let
        literalValue :: Lit -> ST s Int
        literalValue l = do
          sign <- VUM.read assignment (abs l)
          return $ signum l * sign
        {-# INLINE literalValue #-}

        assign :: Lit -> ClauseIdx -> ST s ClauseIdx
        assign lit reason = {-# SCC "assign" #-} do
          value <- literalValue lit
          case value of
            1 -> return (-1)  -- already true
            -1 -> return reason -- already false, conflict
            _ -> do
                  VUM.write assignment (abs lit) $ signum lit
                  readPrimVar currentLevel >>= VUM.write varLevel (abs lit)
                  VUM.write varReason (abs lit) reason
                  GrowVec.push trail lit
                  GrowVec.forM_ (occurrences V.! litIndex lit) $ \c -> do
                    GrowVec.modify trueCount (+1) c
                  -- visit every clause even after a conflict, because
                  -- unassign will decrement them all
                  GrowVec.foldM' (\ok c -> (\r -> if ok == -1 then r else ok) <$> falsify c)  (-1) (occurrences V.! litIndex (negate lit))

        falsify :: ClauseIdx -> ST s ClauseIdx
        falsify c = do
          GrowVec.modify falseCount (+1) c
          false <- GrowVec.read falseCount c
          true <- GrowVec.read trueCount c
          size <- clauseSize db c
          if true > 0 || false < size - 1 then return (-1)
          else if false == size then return c
          else queueUnassigned c >> return (-1)

        queueUnassigned :: ClauseIdx -> ST s ()
        queueUnassigned c = do
          clause <- clauseAt db c
          let go :: Int -> ST s Lit
              go i
                | i == VU.length clause = error "a unit clause must have exactly one unassigned literal"
                | otherwise = do
                    let lit = VU.unsafeIndex clause i
                    val <- literalValue lit
                    if val == 0 then return lit else go (i + 1)
          unassigned <- go 0
          GrowVec.push queue (unassigned, c)

        checkReasonInvariant :: ClauseIdx -> ST s ()
        checkReasonInvariant c = do
          when (c /= -1) $ do
            clause <- clauseAt db c
            VU.forM_ clause $ \lit -> do
              val <- literalValue lit
              assert "falsified clause must have all false literals" (val == -1)
          t <- GrowVec.toList trail
          counter <- newPrimVar (0::Int)
          forM_ t $ \lit -> do
            reason <- VUM.read varReason (abs lit)
            when (reason == -1) (modifyPrimVar counter (+1))
            level <- VUM.read varLevel (abs lit)
            countVal <- readPrimVar counter
            assert ("level must match" ++ show level ++ ":" ++ show countVal) (level == countVal)
            when (reason /= -1) $ do
              clause <- clauseAt db reason
              assert "must have reason" (VU.elem lit clause)
              VU.forM_ clause $ \l -> do
                val <- literalValue l
                assert "must be false" (l == lit || val == -1)

        propagate = {-# SCC "propagate" #-} do
          pending <- GrowVec.pop queue
          case pending of
              Just (lit, clause) -> do
                ok <- assign lit clause
                if ok == -1 then
                  propagate
                else do
                  GrowVec.clear queue
                  return ok
              Nothing -> return (-1)

        undoToMark mark = do
          h <- GrowVec.height trail
          when (h > mark) $ do
            popped <- GrowVec.pop trail
            case popped of
              Just lit -> unassign lit >> undoToMark mark
              Nothing -> error "the trail is shorter than the mark"

        undoTo :: Int -> ST s ()
        undoTo toLevel = {-# SCC "undoTo" #-} do
          level <- readPrimVar currentLevel
          forM_ [1..level - toLevel] $ \_ -> do
            levelMark <- GrowVec.pop stack
            undoToMark $ fromJust levelMark
          writePrimVar currentLevel toLevel

        unassign lit = do
          VUM.write assignment (abs lit) 0
          GrowVec.forM_ (occurrences V.! litIndex lit) $ \clausIdx -> do
            GrowVec.modify trueCount (subtract 1) clausIdx
          GrowVec.forM_ (occurrences V.! litIndex (-lit)) $ \clausIdx -> do
            GrowVec.modify falseCount (subtract 1) clausIdx

        touchLit l = do
          inc' <- readPrimVar inc
          value <- VUM.read activity (abs l)
          let after = value + inc'
          VUM.write activity (abs l) after
          when (after >= 1e100) $ do
             modifyPrimVar inc (/1e100)
             forM_ [1..nVars] $ \i -> do
               VUM.modify activity (/1e100) i

        analysis c = {-# SCC analysis #-} do
          let loop :: Int -> IS.IntSet -> ST s IS.IntSet
              loop n workingClause
                  | n < 0 = error "ran off the trail"
                  | otherwise = do
                      done <- is1UIP workingClause
                      if done
                       then return workingClause
                       else do
                         lit <- GrowVec.read trail n
                         if IS.member (negate lit) workingClause
                            then do
                              reason <- VUM.read varReason (abs lit)
                              assert "got decision variable in analysis" $ reason /= -1
                              clause <- clauseAt db reason
                              touchLit lit
                              loop (n - 1) $ resolve lit workingClause clause
                            else
                              loop (n - 1) workingClause

          stackHeight <- GrowVec.height trail
          clause <- clauseAt db c
          VU.forM_ clause touchLit
          modifyPrimVar inc (/0.95)
          learned <- loop (stackHeight - 1) $ clauseToSet clause
          filtered <- filterM (fmap (/= 0) . VUM.read varLevel . abs) $ IS.toList learned
          emitRup filtered
          return filtered

        backjumpLevel clause = do
          level <- readPrimVar currentLevel
          levels <- mapM (VUM.read varLevel . abs) clause
          return $ maximum $ 0:filter (/=level) levels

        is1UIP clause = {-# SCC is1UIP #-} do
          let folder level acc lit
                | acc == 2 = return 2
                | otherwise = do
                    litLevel <- VUM.read varLevel (abs lit)
                    return $ if level == litLevel then acc + 1 else acc
          level <- readPrimVar currentLevel
          count <- foldM (folder level) (0::Int) (IS.toList clause)
          return $ count == 1

        search = do
          c <- propagate
          when debug $ checkReasonInvariant c
          if c /= -1
             then do
               level <- readPrimVar currentLevel
               if level == 0
                 then do
                   emitRup []
                   return Nothing
                else do
                  learned <- analysis c
                  backjump <- backjumpLevel learned
                  undoTo backjump
                  learnedClauseIdx <- addClause db learned
                  GrowVec.push trueCount 0
                  GrowVec.push falseCount $ length learned - 1
                  forM_ learned $ \lit -> do
                    litLevel <- VUM.read varLevel (abs lit)
                    GrowVec.push (occurrences V.! litIndex lit) learnedClauseIdx
                    when (level == litLevel) $ do
                      GrowVec.push queue (lit, learnedClauseIdx)
                  search
             else do
              nextBranch <- chooseNextBranch
              case nextBranch of
                0 -> do
                  satisfying <- GrowVec.toList trail
                  return $ Just satisfying
                v -> do
                  modifyPrimVar currentLevel (+1)
                  mark <- GrowVec.height trail
                  GrowVec.push stack mark
                  GrowVec.push queue (v, -1)
                  search

        chooseNextBranch =
          let folder (maxVar, maxVal) idx elemVal = do
                assignmentVal <- literalValue idx
                if assignmentVal /= 0 || idx == 0 || maxVal >= elemVal
                  then return (maxVar, maxVal)
                else do
                  return (idx, elemVal)
          in fst <$> VUM.ifoldM' folder (0, -1.0) activity

      forM_ [0..nClauses-1] $ \c -> do
        clause <- clauseAt db c
        when (VU.length clause == 1) $ do
          GrowVec.push queue (VU.unsafeIndex clause 0, c)

      search

resolve :: Int -> IS.IntSet -> Clause -> IS.IntSet
resolve on working with
  | not ((VU.elem (negate on) with && IS.member on working) || (VU.elem on with && IS.member (negate on) working)) = error $ show ("can't resolve", on, IS.toList working, VU.toList with)
  | otherwise = IS.filter (\x -> x /= on && x /= negate on) $ IS.union working $ clauseToSet with

assert :: Monad m => String -> Bool -> m ()
assert reason cond = unless cond (error reason)

clauseToSet :: Clause -> IS.IntSet
clauseToSet = VU.foldl' (flip IS.insert) IS.empty

inspectionTestResult :: Result
inspectionTestResult = $(inspectTest $ mkObligation 'cdcl (NoUseOf
  -- these must be inlined
  [ 'GrowVec.push
  , 'GrowVec.pop
  , 'GrowVec.height
  , 'GrowVec.clear
  , 'GrowVec.read
  , 'GrowVec.modify
  , 'GrowVec.forM_
  , 'GrowVec.foldM'
  , 'GrowVec.filterM
  , 'GrowVec.slice
  ]))
