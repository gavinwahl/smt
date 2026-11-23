{-# LANGUAGE RecordWildCards, TemplateHaskell #-}
{-# OPTIONS_GHC -fplugin=Test.Inspection.Plugin #-}
module Cdcl (cdcl, cdclRup, inspectionTestResult, resolve, clauseDbToList) where

import Data.List (nub, sortOn)
import Control.Monad.ST
import Data.STRef
import Control.Monad
import Data.Primitive.PrimVar
import Data.Primitive.Types
import Control.Monad.Primitive
import qualified Data.Vector.Unboxed.Mutable as VUM
import qualified Data.Set as S
import Test.Inspection
import Data.Bits (countLeadingZeros, finiteBitSize, shiftL)
import Data.Ord
import GHC.Stack
import Data.Maybe

import qualified Data.Vector.Unboxed as VU

import qualified GrowVec
import Lits


data ClauseDB s = ClauseDB
  { literals :: !(GrowVec.GrowVec s Lit)
  , starts :: !(GrowVec.GrowVec s Int)
  , originalClauseCount :: !Int
    -- either LBD score or -1 for deleted
  , lbds :: !(GrowVec.GrowVec s Int)
  }

buildClauseDb :: (PrimMonad m) => [[Lit]] -> m (ClauseDB (PrimState m))
buildClauseDb formula = do
    literals <- GrowVec.fromVec literalVec
    let startsVec = VU.fromList startList
        originalClauseCount = VU.length startsVec - 1
    starts <- GrowVec.fromVec startsVec
    lbds <- GrowVec.replicate originalClauseCount 0
    return ClauseDB { .. }
  where
    -- Remove repeated literals because the watched literals must be different.
    clauseVecs = map (VU.fromList . nub) formula
    literalVec = VU.concat clauseVecs
    startList = scanl (\x c -> x + VU.length c) 0 clauseVecs

{-# INLINE getClauseCount #-}
getClauseCount :: (PrimMonad m) => ClauseDB (PrimState m) -> m Int
getClauseCount db = subtract 1 <$> GrowVec.height (starts db)

findUnitClauses :: (PrimMonad m) => ClauseDB (PrimState m) -> m [(ClauseIdx, Lit)]
findUnitClauses db = do
  live <- liveClauses db
  units <- forM live $ \idx -> do
    clause <- borrowClause db idx
    if VUM.length clause == 1
      then do
        first <- VUM.read clause 0
        return $ Just (idx, first)
      else return Nothing
  return $ catMaybes units

clauseDbToList :: (PrimMonad m) => ClauseDB (PrimState m) -> m [[Lit]]
clauseDbToList db = do
  n <- getClauseCount db
  forM [0..n-1] $ \c -> do
    clause <- borrowClause db c
    VUM.foldr' (:) [] clause

-- may not be retained across addClause
{-# INLINE borrowClause #-}
borrowClause :: (HasCallStack, PrimMonad m) => ClauseDB (PrimState m) -> Int -> m (VUM.MVector (PrimState m) Lit)
borrowClause db idx = do
  starts <- GrowVec.borrow (starts db)
  start <- VUM.read starts idx
  end <- VUM.read starts (idx + 1)
  GrowVec.slice start (end - start) (literals db)

addLearnedClause :: (PrimMonad m) => ClauseDB (PrimState m) -> [Lit] -> Int -> m ClauseIdx
addLearnedClause db@ClauseDB { .. } clause lbd = do
  forM_ clause $ GrowVec.push literals
  count <- getClauseCount db
  end <- GrowVec.read starts count
  GrowVec.push starts (end + length clause)
  GrowVec.push lbds lbd
  return count

deleteClause :: (PrimMonad m) => ClauseDB (PrimState m) -> ClauseIdx -> m ()
deleteClause db i = do
  GrowVec.write (lbds db) i (-1)

learnedClauseCount :: (PrimMonad m) => ClauseDB (PrimState m) -> m Int
learnedClauseCount db = do
  count <- getClauseCount db
  return $ count - originalClauseCount db

isClauseDeleted :: (PrimMonad m) => ClauseDB (PrimState m) -> ClauseIdx -> m Bool
isClauseDeleted db i = do
  lbd <- GrowVec.read (lbds db) i
  return $ lbd == -1

liveClauses :: (PrimMonad m) => ClauseDB (PrimState m) -> m [ClauseIdx]
liveClauses db = do
  count <- getClauseCount db
  filterM (fmap not . isClauseDeleted db) [0..count-1]

learnedClauseInfo :: (PrimMonad m) => ClauseDB (PrimState m) -> m [(ClauseIdx, Int, Int)]
learnedClauseInfo db = do
  count <- getClauseCount db
  liveIndices <- filterM (fmap not . isClauseDeleted db) [originalClauseCount db..count-1]
  forM liveIndices $ \i -> do
    lbd <- GrowVec.read (lbds db) i
    clause <- borrowClause db i
    return (i, lbd, VUM.length clause)

buildWatches :: (PrimMonad m) => Int -> ClauseDB (PrimState m) -> m (LitMap (GrowVec.GrowVec (PrimState m) ClauseIdx))
buildWatches nVars db = do
  watches <- newLitMap nVars (GrowVec.new @_ @ClauseIdx 3)
  liveIndices <- liveClauses db
  forM_ liveIndices $ \c -> do
    clause <- borrowClause db c
    when (VUM.length clause >= 2) $ do
      lit1 <- VUM.unsafeRead clause 0
      lit2 <- VUM.unsafeRead clause 1
      GrowVec.push (watches `atLit` lit1) c
      GrowVec.push (watches `atLit` lit2) c
  return watches

lubyAt :: Int -> Int
lubyAt i
  | i <= 0    = error "Index must be >= 1"
  | i == full = 1 `shiftL` (k - 1)
  | otherwise = lubyAt (i - (1 `shiftL` (k - 1)) + 1)
  where
    -- k is the smallest integer such that 2^k - 1 >= i
    k    = finiteBitSize i - countLeadingZeros i
    full = (1 `shiftL` k) - 1

{-# INLINE modifyAndReadPrimVar #-}
modifyAndReadPrimVar :: (Prim a, PrimMonad m) => PrimVar (PrimState m) a -> (a -> a) -> m a
modifyAndReadPrimVar ref f = do
  x <- readPrimVar ref
  let newVal = f x
  writePrimVar ref newVal
  return newVal

type ClauseIdx = Int
type Level = Int

noClause :: ClauseIdx
noClause = -1

cdcl :: Int -> [[Int]] -> Maybe [Int]
cdcl nVars formula = runST $ cdclCore nVars formula False (const $ return ()) 2000 300

cdclRup :: Int -> [[Int]] -> ([[Int]], Maybe [Int])
cdclRup nVars formula = runST $ do
  rupCollector <- newSTRef []
  let emitRup clause = modifySTRef' rupCollector (clause:)
  model <- cdclCore nVars formula True emitRup 5 10
  rup <- readSTRef rupCollector
  return (reverse rup, model)

{-# INLINE cdclCore #-}
cdclCore :: Int -> [[Int]] -> Bool -> ([Int] -> ST s ()) -> Int -> Int -> ST s (Maybe [Int])
cdclCore nVars formula debug emitRup firstPrune pruneRaise
  | any null formula = emitRup [] >> return Nothing
  | otherwise = do
      db <- buildClauseDb (map (map fromDimacs) formula)
      watches <- buildWatches nVars db
      -- variable -> -1, 0, 1.
      assignment <- newVarMap nVars 0
      varLevel <- newVarMap nVars 0
      varReason <- newVarMap nVars 0
      -- index into the trail, pointing at the next literal to propagate
      (queueHeadRef :: PrimVar s Int) <- newPrimVar (0::Int)
      (trail :: GrowVec.GrowVec s Lit) <- GrowVec.new nVars
      (stack :: GrowVec.GrowVec s Int) <- GrowVec.new 10
      activity <- newVarMap nVars 0.0
      incRef :: PrimVar s Double <- newPrimVar 1
      restartBudgetRef <- newPrimVar (100::Int)
      restartsRef <- newPrimVar (0::Int)
      phases <- newVarMap nVars (-1::Int)
      pruneIntervalRef <- newPrimVar firstPrune
      nextPruneAtRef <- newPrimVar firstPrune

      let
        literalValue :: Lit -> ST s Int
        literalValue l = do
          val <- readVarMap assignment (var l)
          return $ sign l * val
        {-# INLINE literalValue #-}

        assign :: Lit -> ClauseIdx -> ST s ()
        assign lit reason = do
          when debug $ do
            value <- literalValue lit
            assert "can't assign conflict or already assigned" $ value == 0
          writeVarMap phases (var lit) $ sign lit
          writeVarMap assignment (var lit) $ sign lit
          GrowVec.height stack >>= writeVarMap varLevel (var lit)
          writeVarMap varReason (var lit) reason
          GrowVec.push trail lit

        falsifyWatches :: Lit -> ST s ClauseIdx
        falsifyWatches p = {-# SCC falsifyWatches #-} do
          conflictRef <- newPrimVar noClause
          let
            findReplacement clause = do
              let loop idx | idx == VUM.length clause = return Nothing
                           | otherwise = do
                               litVal <- literalValue =<< VUM.read clause idx
                               if litVal == -1
                                 then loop $ idx + 1
                                 else return $ Just idx
              loop 2
            visitClause :: ClauseIdx -> ST s Bool
            visitClause c = do
              clause <- borrowClause db c
              first <- VUM.read clause 0
              when (first == p) $ VUM.swap clause 0 1
              otherLit <- VUM.read clause 0
              otherVal <- literalValue otherLit
              if otherVal == 1
                then
                  return True
                else
                  do
                    replacement <- findReplacement clause
                    case replacement of
                      Just i -> do
                        newWatch <- VUM.read clause i
                        GrowVec.push (watches `atLit` newWatch) c
                        VUM.swap clause i 1
                        return False
                      Nothing | otherVal == 0 -> do
                        assign otherLit c
                        return True
                      Nothing | otherVal == -1 -> do
                        writePrimVar conflictRef c
                        return True
                      _ -> assert "unknown assignment?" False >> return False
            walk :: ClauseIdx -> ST s Bool
            walk c = do
              conflict <- readPrimVar conflictRef
              if conflict == noClause
                then visitClause c
                else return True

          GrowVec.filterM walk (watches `atLit` p)
          readPrimVar conflictRef

        checkReasonInvariant :: ClauseIdx -> ST s ()
        checkReasonInvariant conflict = do
          when (conflict /= noClause) $ do
            clause <- borrowClause db conflict
            VUM.forM_ clause $ \lit -> do
              val <- literalValue lit
              assert "falsified clause must have all false literals" (val == -1)
          t <- GrowVec.toList trail
          counter <- newPrimVar (0::Int)
          forM_ t $ \lit -> do
            val <- literalValue lit
            assert "every trail literal must be true" $ val == 1
            reason <- readVarMap varReason (var lit)
            when (reason == noClause) (modifyPrimVar counter (+1))
            level <- readVarMap varLevel (var lit)
            countVal <- readPrimVar counter
            assert ("level must match" ++ show level ++ ":" ++ show countVal) (level == countVal)
            when (reason /= noClause) $ do
              deleted <- isClauseDeleted db reason
              unless deleted $ do
                clause <- borrowClause db reason
                firstLit <- VUM.read clause 0
                assert "trail reason must be first literal" (firstLit == lit)
                VUM.forM_ clause $ \l -> do
                  val <- literalValue l
                  assert "must be false" (l == lit || val == -1)

        checkWatchesInvariant :: ST s ()
        checkWatchesInvariant = do
          liveIndices <- liveClauses db
          size2ClauseCountRef <- newPrimVar (0::Int)
          forM_ liveIndices $ \c -> do
            clause <- borrowClause db c
            when (VUM.length clause >= 2) $ do
              modifyPrimVar size2ClauseCountRef (+1)
              lit1 <- VUM.read clause 0
              lit2 <- VUM.read clause 1
              lit1Val <- literalValue lit1
              lit2Val <- literalValue lit2
              lit1Watches <- GrowVec.toList (watches `atLit` lit1)
              lit2Watches <- GrowVec.toList (watches `atLit` lit2)
              assert "first literal must be watched" (c `elem` lit1Watches)
              assert "second literal must be watched" (c `elem` lit2Watches)
              assert "if a watched literal is false, the other watched literal is true." $
                  (lit1Val /= -1 || lit2Val == 1) &&
                  (lit2Val /= -1 || lit1Val == 1)
          forLitsM_ watches $ \watch -> do
            GrowVec.forM_ watch $ \c ->
              do
                deleted <- isClauseDeleted db c
                assert "Deleted clause can not be referenced in watchlist" $ not deleted
          let step s w = (s+) <$> GrowVec.height w
          size2ClauseCount <- readPrimVar size2ClauseCountRef
          watchedCount <- foldLitsM' step 0 watches
          assert "total two watchers per non-unit clause" $ size2ClauseCount * 2 == watchedCount

        dequeue = do
          queueHead <- readPrimVar queueHeadRef
          trailHeight <- GrowVec.height trail
          if queueHead < trailHeight then do
             modifyPrimVar queueHeadRef (+1)
             val <- GrowVec.read trail queueHead
             return $ Just val
          else do
            return Nothing

        propagate = do
          pending <- dequeue
          case pending of
              Just lit -> do
                conflict <- falsifyWatches (neg lit)
                if conflict == noClause
                  then propagate
                  else return conflict
              Nothing -> return noClause

        undoTo :: Int -> ST s ()
        undoTo toLevel = {-# SCC "undoTo" #-} do
          height <- GrowVec.height stack
          assert "can't undo up" $ toLevel <= height
          when (toLevel < height) $ do
            mark <- GrowVec.read stack toLevel
            h <- GrowVec.height trail
            forM_ [h - 1, h - 2 .. mark] $ \n -> do
              GrowVec.read trail n >>= unassign
            GrowVec.truncate trail mark
            writePrimVar queueHeadRef mark
          GrowVec.truncate stack toLevel

        unassign lit = writeVarMap assignment (var lit) 0

        touchLit l = do
          inc <- readPrimVar incRef
          value <- readVarMap activity (var l)
          let after = value + inc
          writeVarMap activity (var l) after
          when (after >= 1e100) $ do
             modifyPrimVar incRef (/1e100)
             forM_ (allVars nVars) $ modifyVarMap activity (/1e100)

        analysis c = {-# SCC analysis #-} do
          currentLevel <- GrowVec.height stack

          let annotate = VUM.foldM' annotateLitLevel S.empty
              annotateLitLevel set lit = do
                level <- readVarMap varLevel (var lit)
                return $ S.insert (level, lit) set
              is1UIP workingClause =
                case S.toDescList workingClause of
                  [_] -> True
                  (l1, _):(l2, _):_ -> l2 < l1
                  _ -> False
              loop :: Int -> S.Set (Level, Lit) -> ST s (S.Set (Level, Lit))
              loop n workingClause
                  | n < 0 = error "ran off the trail"
                  | is1UIP workingClause = return workingClause
                  | otherwise = do
                     lit <- GrowVec.read trail n
                     if S.member (currentLevel, neg lit) workingClause
                        then do
                          reason <- readVarMap varReason (var lit)
                          assert "got decision variable in analysis" $ reason /= noClause
                          touchLit lit
                          clause <- borrowClause db reason
                          annotatedClause <- annotate clause
                          loop (n - 1) $ resolve (currentLevel, lit) workingClause annotatedClause
                        else
                          loop (n - 1) workingClause

          clause <- borrowClause db c
          VUM.forM_ clause touchLit
          modifyPrimVar incRef (/0.95)
          trailHeight <- GrowVec.height trail
          workingClause <- S.toDescList <$> (loop (trailHeight - 1) =<< annotate clause)
          let noLevelZero = takeWhile ((/=0) . fst) workingClause
              lbd = S.size $ S.fromList $ map fst noLevelZero
              learned = map snd noLevelZero
          emitRup $ map toDimacs learned
          return $ case workingClause of
                     (_, _):(l2, _):_ -> (l2, learned, lbd)
                     _ -> (0, learned, lbd)

        search = do
          conflict <- propagate
          when debug $ checkReasonInvariant conflict
          if conflict /= noClause
             then do
               modifyPrimVar restartBudgetRef (subtract 1)
               level <- GrowVec.height stack
               if level == 0
                 then do
                   emitRup []
                   return Nothing
                 else do
                  (backjump, learned, lbd) <- analysis conflict
                  undoTo backjump
                  learnedClauseIdx <- addLearnedClause db learned lbd
                  case learned of
                    a:b:_ -> do
                      GrowVec.push (watches `atLit` a) learnedClauseIdx
                      GrowVec.push (watches `atLit` b) learnedClauseIdx
                    _ -> return ()
                  assign (head learned) learnedClauseIdx
                  search
            else do
              budget <- readPrimVar restartBudgetRef
              when (budget <= 0) restart
              when debug checkWatchesInvariant
              nextBranch <- chooseNextBranch
              case nextBranch of
                Nothing -> do
                  satisfying <- GrowVec.toList trail
                  return $ Just $ map toDimacs satisfying
                Just v -> do
                  phase <- readVarMap phases v
                  mark <- GrowVec.height trail
                  GrowVec.push stack mark
                  assign (withSign v phase) noClause
                  search

        restart = do
          restarts <- modifyAndReadPrimVar restartsRef (1+)
          writePrimVar restartBudgetRef (100 * lubyAt restarts)
          undoTo 0
          count <- learnedClauseCount db
          threshold <- readPrimVar nextPruneAtRef
          when (count > threshold) pruneLearned

        pruneLearned = do
          interval <- modifyAndReadPrimVar pruneIntervalRef (+pruneRaise)
          modifyPrimVar nextPruneAtRef (+interval)
          learned <- learnedClauseInfo db
          let atRisk = filter (\(_, score, len) -> score > 2 && len > 2) learned
              remove = take (length atRisk `div` 2) $ sortOn (\(_, score, _) -> Down score) atRisk
          forM_ remove $ \(i, _, _) -> deleteClause db i
          forLitsM_ watches $ \watch -> do
            GrowVec.filterM (fmap not . isClauseDeleted db) watch

        chooseNextBranch = {-# SCC "chooseNextBranch" #-}
          let folder best@(_, maxVal) v elemVal = do
                assignmentVal <- readVarMap assignment v
                if assignmentVal /= 0 || maxVal >= elemVal
                  then return best
                else do
                  return (Just v, elemVal)
          in fst <$> ifoldVarsM' folder (Nothing, -1.0) activity

        assignUnit (clause, lit) = do
          val <- literalValue lit
          when (val == 0) $ assign lit clause
          return $ val == -1

      units <- findUnitClauses db
      unitConflicts <- filterM assignUnit units
      if null unitConflicts
        then search
        else emitRup [] >> return Nothing

resolve :: (Level, Lit) -> S.Set (Level, Lit) -> S.Set (Level, Lit) -> S.Set (Level, Lit)
resolve on@(level, lit) working with = S.delete on $ S.delete on' $ S.union working with
  where on' = (level, neg lit)

assert :: (HasCallStack, Show a, Monad m) => a -> Bool -> m ()
assert reason cond = unless cond (error $ show reason)

inspectionTestResult :: [Result]
inspectionTestResult = [$(inspectTest $ mkObligation 'cdcl (NoUseOf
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
  , 'GrowVec.truncate
  , 'GrowVec.swap
  , 'GrowVec.borrow
  , 'GrowVec.write
  ]))]
