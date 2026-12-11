{-# LANGUAGE RecordWildCards, TemplateHaskell, TypeFamilies, PatternSynonyms, DerivingStrategies #-}
{-# OPTIONS_GHC -fplugin=Test.Inspection.Plugin #-}
module Cdcl (cdcl, cdclStats, cdclRup, inspectionTestResult) where

import Data.List (sortOn, nub)
import Control.Monad.ST
import Data.STRef
import Control.Monad
import Data.Primitive.PrimVar
import Control.Monad.Primitive
import qualified Data.Vector.Unboxed.Mutable as VUM
import qualified Data.Vector.Unboxed as VU
import qualified Data.Vector.Generic as VG
import qualified Data.Vector.Generic.Mutable as VGM
import qualified Data.IntSet as IS
import Test.Inspection
import Data.Ord
import Data.Word

import qualified GrowVec
import Lits
import ClauseDB
import qualified VarHeap
import Utils
import Counters
import qualified MovingAverage


buildWatches :: (PrimMonad m) => Int -> ClauseDB (PrimState m) -> m (LitMap (GrowVec.GrowVec (PrimState m) ClauseIdx))
buildWatches nVars db = do
  watches <- newLitMap nVars (GrowVec.new @_ @ClauseIdx 3)
  forClausesM_ db $ \c _ clause ->
    when (VUM.length clause >= 2) $ do
      lit1 <- VUM.unsafeRead clause 0
      lit2 <- VUM.unsafeRead clause 1
      GrowVec.push (watches `atLit` lit1) c
      GrowVec.push (watches `atLit` lit2) c
  return watches

replaceWatch :: (PrimMonad m) => ClauseIdx -> ClauseIdx -> GrowVec.GrowVec (PrimState m) ClauseIdx -> m ()
replaceWatch old new watches = loop 0 =<< GrowVec.height watches
  where loop n len
          | n == len = error "replaced clause not found"
          | otherwise = do
              val <- GrowVec.read watches n
              if val == old
                 then GrowVec.write watches n new
                 else loop (n + 1) len

type Level = Int

cdcl :: Int -> [[Int]] -> Maybe [Int]
cdcl nVars formula = fst $ cdclStats nVars formula

cdclStats :: Int -> [[Int]] -> (Maybe [Int], [(Counter, Int)])
cdclStats nVars formula = runST $ cdclCore nVars formula False (const $ return ()) 2000 300 0.2

cdclRup :: Int -> [[Int]] -> ([[Int]], Maybe [Int])
cdclRup nVars formula = runST $ do
  rupCollector <- newSTRef []
  let emitRup getClause = do
        clause <- getClause
        modifySTRef' rupCollector (clause:)
  (model, _) <- cdclCore nVars formula True emitRup 5 10 0.1
  rup <- readSTRef rupCollector
  return (reverse rup, model)

-- Values from 10 to 40 give approximately the same number of conflicts.
-- Setting too low makes undoing/redoing the trail take more time.
minRestartConflicts :: Int
minRestartConflicts = 20

{-# INLINE cdclCore #-}
cdclCore :: Int -> [[Int]] -> Bool -> (ST s [Int] -> ST s ()) -> Int -> Int -> Double -> ST s (Maybe [Int], [(Counter, Int)])
cdclCore nVars formula debug emitRup firstPrune pruneRaise maxGarbage
  | any null formula = emitRup (return []) >> return (Nothing, [])
  | otherwise = do
      db <- buildClauseDb (map (map fromDimacs) formula)
      watches <- buildWatches nVars db
      -- variable -> -1, 0, 1.
      assignment <- newVarMap nVars 0
      varLevel <- newVarMap nVars (0::Level)
      varReason <- newVarMap nVars noClause
      -- index into the trail, pointing at the next literal to propagate
      (queueHeadRef :: PrimVar s Int) <- newPrimVar (0::Int)
      (trail :: GrowVec.GrowVec s Lit) <- GrowVec.new nVars
      (stack :: GrowVec.GrowVec s Int) <- GrowVec.new 10
      activity <- newVarMap nVars 0.0
      incRef :: PrimVar s Double <- newPrimVar 1
      phases <- newVarMap nVars (-1::Int)
      varheap <- VarHeap.new nVars activity
      seen <- newVarMap nVars Clear
      learnedBuffer <- GrowVec.new 10
      unmarkBuffer <- GrowVec.new 10
      counters <- makeCounters
      slowLbdAvg <- MovingAverage.new 100_000
      fastLbdAvg <- MovingAverage.new 33

      nextRestartAtRef <- newPrimVar minRestartConflicts
      nextPruneAtRef <- newPrimVar firstPrune

      let
        literalValue :: Lit -> ST s Int
        literalValue l = do
          val <- readVarMap assignment (var l)
          return $ litValue l val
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
        falsifyWatches falseLit = {-# SCC falsifyWatches #-} do
          conflictRef <- newPrimVar noClause
          let
            noReplacement = -1
            keepWatch = True
            dropWatch = False
            -- Return the index (or noReplacement) of a true or unassigned
            -- literal to replace falseLit
            findReplacement clause = do
              let loop idx | idx == VUM.length clause = return noReplacement
                           | otherwise = do
                               litVal <- literalValue =<< VUM.read clause idx
                               if litVal == -1
                                 then loop $ idx + 1
                                 else return idx
              loop 2
            -- c watches falseLit, and falseLit is now false.
            -- If the other watch is true, c keeps watching falseLit.
            -- If another literal of c is not false, that literal replaces
            -- falseLit as a watch.
            -- If the other watch is unassigned, c is unit and assigns it.
            -- If the other watch is false, c is the conflict.
            -- The other watch is moved to slot 0. A reason clause must have
            -- its implied literal first.
            visitClause :: ClauseIdx -> ST s Bool
            visitClause c = do
              clause <- borrowClause db c
              first <- VUM.read clause 0
              when (first == falseLit) $ VUM.swap clause 0 1
              otherLit <- VUM.read clause 0
              otherVal <- literalValue otherLit
              if otherVal == 1 then
                return keepWatch
              else do
                replacement <- findReplacement clause
                if replacement == noReplacement then do
                  if otherVal == 0
                    then assign otherLit c  -- c is now unit
                    else writePrimVar conflictRef c
                  return keepWatch
                else do
                  newWatch <- VUM.read clause replacement
                  GrowVec.push (watches `atLit` newWatch) c
                  VUM.swap clause replacement 1
                  return dropWatch
            walk :: ClauseIdx -> ST s Bool
            walk c = do
              conflict <- readPrimVar conflictRef
              if conflict == noClause
                then visitClause c
                else return keepWatch

          GrowVec.filterM walk (watches `atLit` falseLit)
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
            when (reason /= noClause && reason /= clauseGone) $ do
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
          size2ClauseCountRef <- newPrimVar (0::Int)
          forClausesM_ db $ \c _ clause ->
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

        checkVarHeap = do
          forM_ (allVars nVars) $ \v -> do
            val <- readVarMap assignment v
            inserted <- VarHeap.inHeap varheap v
            assert "all unassigned variables must be in the heap" $ val /= 0 || inserted

        checkSeen = do
          forM_ (allVars nVars) $ \v -> do
            flag <- readVarMap seen v
            assert ("nothing can be left in seen after analysis", v) $ flag == Clear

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
            -- Every assignment is a push onto the trail, so we can derive the
            -- count since the last undo by how far down the trail we've gone.
            -- More efficient to do here than on every assign.
            incrementCounter counters Propagations (h - mark)
            writePrimVar queueHeadRef mark
          GrowVec.truncate stack toLevel

        unassign lit = do
          writeVarMap assignment (var lit) 0
          VarHeap.insert varheap (var lit)

        bumpActivity l = do
          inc <- readPrimVar incRef
          value <- readVarMap activity (var l)
          let after = value + inc
          writeVarMap activity (var l) after
          VarHeap.bumped varheap (var l)
          when (after >= 1e100) $ do
             modifyPrimVar incRef (/1e100)
             forM_ (allVars nVars) $ modifyVarMap activity (/1e100)

        decayActivity = modifyPrimVar incRef (/0.95)

        analysis conflict = {-# SCC "analysis" #-} do
          -- Start with the conflict clause. While it contains more than one literal
          -- from the current decision level, take the most recently assigned of them
          -- and replace it with the other literals of its reason clause. What remains
          -- is the learned clause. The backjump level is the second-highest level in
          -- it, or 0 if it has only one literal.
          currentLevel <- GrowVec.height stack
          currentCount <- newPrimVar (0::Int)
          let mergeClause clause = do
                VUM.forM_ clause $ \lit -> do
                  level <- readVarMap varLevel (var lit)
                  isSeen <- (Seen ==) <$> readVarMap seen (var lit)
                  unless (level == 0 || isSeen) $ do
                    writeVarMap seen (var lit) Seen
                    bumpActivity lit
                    if level == currentLevel
                       then modifyPrimVar currentCount (1+)
                       else do
                         GrowVec.push learnedBuffer lit
              nextSeen :: Int -> ST s (Int, Lit)
              nextSeen (-1) = error "nextSeen ran off the trail"
              nextSeen trailIndex = do
                lit <- GrowVec.read trail trailIndex
                isSeen <- (Seen ==) <$> readVarMap seen (var lit)
                if isSeen
                  then return (trailIndex, lit)
                  else nextSeen (trailIndex - 1)
              loop :: Int -> ST s Lit
              loop trailIndex = do
                (index, lit) <- nextSeen trailIndex
                count <- modifyAndReadPrimVar currentCount (subtract 1)
                if count == 0
                   then return lit
                   else do
                      reason <- readVarMap varReason (var lit)
                      assert "got decision variable in analysis" $ reason /= noClause
                      mergeClause =<< borrowClause db reason
                      writeVarMap seen (var lit) Clear
                      loop (index - 1)
              postprocessLearned uip = do
                slice <- GrowVec.tail learnedBuffer
                let step (highestLevel, highestIndex, !set) index lit = do
                      level <- readVarMap varLevel (var lit)
                      if level > highestLevel
                       then return (level, index, IS.insert level set)
                       else return (highestLevel, highestIndex, IS.insert level set)
                (backjump, index, levelSet) <- VUM.ifoldM' step (0, 0, IS.empty) slice
                GrowVec.write learnedBuffer 0 (neg uip)
                when (index > 0) $ GrowVec.swap learnedBuffer 1 (index + 1)
                return (backjump, 1 + IS.size levelSet)

          -- learnedBuffer holds the learned clause, with slot 0 reserved for
          -- the asserting literal. After resolution, the asserting literal is
          -- placed into slot 0 and a literal at the backjump level is swapped
          -- into slot 1.
          GrowVec.clear learnedBuffer
          GrowVec.push learnedBuffer $ fromDimacs 0  -- save space for asserting literal

          clause <- borrowClause db conflict
          mergeClause clause  -- start learnedBuffer with the conflict clause
          trailHeight <- GrowVec.height trail
          uip <- loop (trailHeight - 1)  -- resolve down the trail
          learnedLiteralCount <- GrowVec.height learnedBuffer
          incrementCounter counters LearnedLiterals learnedLiteralCount
          minimizeLearned
          minimizedLiteralCount <- GrowVec.height learnedBuffer
          incrementCounter counters MinimizedLearnedLiterals minimizedLiteralCount
          (backjump, lbd) <- postprocessLearned uip

          MovingAverage.update slowLbdAvg (fromIntegral lbd)
          MovingAverage.update fastLbdAvg (fromIntegral lbd)

          GrowVec.forM_ learnedBuffer $ \lit -> do
            writeVarMap seen (var lit) Clear

          when debug $ do
            checkSeen
            checkLearnedClause backjump lbd

          return (backjump, lbd)

        minimizeLearned = {-# SCC minimizeLearned #-} do
          let keep index lit = do
                if index == 0 then
                  return True -- asserting literal is always index 0
                else do
                  toss <- redundant lit
                  when toss $ GrowVec.push unmarkBuffer lit
                  return $ not toss
              -- A literal is redundant when it has a reason and every other
              -- literal of the reason is seen, at level 0, or redundant
              -- itself. Those literals imply it.
              redundant lit = do
                reason <- readVarMap varReason (var lit)
                if reason == noClause then
                  return False
                else do
                  clause <- borrowClause db reason
                  -- Check all but the first literal, because the implied
                  -- literal is always first.
                  vectorAllM marked (VUM.tail clause)
              marked lit = do
                s <- readVarMap seen (var lit)
                case s of
                  NotRedundant -> return False
                  Seen -> return True
                  Clear -> do
                    level <- readVarMap varLevel (var lit)
                    if level == 0
                      then return True
                      else do
                        r <- redundant lit
                        let status = if r then Seen else NotRedundant
                        writeVarMap seen (var lit) status
                        GrowVec.push unmarkBuffer lit
                        return r
          -- analysis uses learnedBuffer to know what to unmark, so it's our
          -- responsibility to unmark what we drop or mark during minimization.
          GrowVec.clear unmarkBuffer
          GrowVec.ifilterM keep learnedBuffer
          GrowVec.forM_ unmarkBuffer $ \lit -> do
            writeVarMap seen (var lit) Clear

        checkLearnedClause backjump lbd = do
          learned <- GrowVec.toList learnedBuffer
          currentLevel <- GrowVec.height stack
          levels <- mapM (readVarMap varLevel . var) learned
          case levels of
            [] -> assert "Learned clause cannot be empty" False
            x:xs -> assert ("First literal is only at current level", learned, levels)
                      $ x == currentLevel && currentLevel `notElem` xs
          assert ("No level-0 in learned clause", learned, levels) $ 0 `notElem` levels
          assert ("Backjump is highest level in the tail", backjump, levels) $
            backjump == maximum (0:drop 1 levels)
          when (length learned >= 2) $ do
            assert ("2nd lit is backjump", backjump, levels) $ levels !! 1 == backjump
          forM_ learned $ \lit -> do
            val <- literalValue lit
            assert ("Every learned literal is false", lit, val) $ val == -1
          assert ("LBD is the number of distinct levels", levels) $
            lbd == length (nub levels)
          assert ("No duplicates in learned clause", learned) $
            length learned == length (nub (map var learned))

        search = do
          conflict <- propagate
          when debug $ checkReasonInvariant conflict
          if conflict /= noClause
             then do
               incrementCounter counters Conflicts 1
               level <- GrowVec.height stack
               if level == 0
                 then do
                   emitRup (return [])
                   return Nothing
                 else do
                  (backjump, lbd) <- analysis conflict
                  decayActivity
                  emitRup (map toDimacs <$> GrowVec.toList learnedBuffer)
                  undoTo backjump
                  learnedClauseIdx <- addLearnedClause db learnedBuffer lbd
                  len <- GrowVec.height learnedBuffer
                  asserting <- GrowVec.read learnedBuffer 0
                  when (len >= 2) $ do
                    secondWatch <- GrowVec.read learnedBuffer 1
                    GrowVec.push (watches `atLit` asserting) learnedClauseIdx
                    GrowVec.push (watches `atLit` secondWatch) learnedClauseIdx
                  assign asserting learnedClauseIdx
                  search
            else do
              nextRestart <- readPrimVar nextRestartAtRef
              conflicts <- getCounter counters Conflicts
              slow <- MovingAverage.read slowLbdAvg
              fast <- MovingAverage.read fastLbdAvg
              nextPrune <- readPrimVar nextPruneAtRef
              let pruneDue = conflicts > nextPrune
                  -- Restart when recent LBDs are worse than the long-term
                  -- average, but not more frequently than minRestartConflicts
                  restartDue = conflicts >= nextRestart && fast > slow * 1.1
              -- Don't delay pruning even if it's not time for a restart. It
              -- only works at level 0 (after a restart), and not pruning costs
              -- more than restarting too early.
              when (pruneDue || restartDue) $ do
                restart
                when pruneDue pruneLearned
              when debug checkWatchesInvariant
              nextBranch <- chooseNextBranch
              case nextBranch of
                Nothing -> do
                  satisfying <- GrowVec.toList trail
                  return $ Just $ map toDimacs satisfying
                Just v -> do
                  incrementCounter counters Decisions 1
                  phase <- readVarMap phases v
                  mark <- GrowVec.height trail
                  GrowVec.push stack mark
                  assign (withSign v phase) noClause
                  search

        restart = do
          incrementCounter counters Restarts 1
          conflicts <- getCounter counters Conflicts
          writePrimVar nextRestartAtRef (conflicts + minRestartConflicts)
          trailHeightBefore <- GrowVec.height trail
          undoTo 0
          trailHeightAfter <- GrowVec.height trail
          incrementCounter counters RestartUndoneLiterals (trailHeightBefore - trailHeightAfter)
          when debug checkVarHeap

        pruneLearned = {-# SCC "pruneLearned" #-} do
          prunes <- incrementAndReadCounter counters Prunes 1
          modifyPrimVar nextPruneAtRef (+ (firstPrune + pruneRaise * prunes))
          learned <- learnedClauses db
          let atRisk = filter (\(_, score, len) -> score > 2 && len > 2) learned
              -- keep lowest LBDs, with newer clauses (implied through higher indexes) as a tiebreak
              remove = take (length atRisk `div` 2) $ sortOn (\(i, score, _) -> (Down score, i)) atRisk
          forM_ remove $ \(i, _, _) -> deleteClause db i
          forLitsM_ watches $ \watch -> do
            GrowVec.filterM (fmap not . isClauseDeleted db) watch
          garbage <- garbageFrac db
          when (garbage >= maxGarbage) $ do
            GrowVec.forM_ trail $ \lit -> do
              level <- readVarMap varLevel (var lit)
              assert "Level must be 0 when compacting" $ level == 0
              writeVarMap varReason (var lit) clauseGone
            incrementCounter counters Compactions 1
            compactDb db clauseMoved

        clauseMoved old new clauseSlice = do
          when (VUM.length clauseSlice >= 2) $ do
            watchedLit1 <- VUM.read clauseSlice 0
            watchedLit2 <- VUM.read clauseSlice 1
            replaceWatch old new (watches `atLit` watchedLit1)
            replaceWatch old new (watches `atLit` watchedLit2)

        chooseNextBranch = {-# SCC "chooseNextBranch" #-} do
          popped <- VarHeap.pop varheap
          case popped of
            Nothing -> return Nothing
            Just v -> do
              assignmentVal <- readVarMap assignment v
              if assignmentVal == 0
                then return $ Just v
                else chooseNextBranch

        assignUnit (clause, lit) = do
          val <- literalValue lit
          when (val == 0) $ assign lit clause
          return $ val == -1

      forM_ (allVars nVars) $ VarHeap.insert varheap

      units <- findUnitClauses db
      unitConflicts <- filterM assignUnit units
      model <- if null unitConflicts
        then search
        else emitRup (return []) >> return Nothing

      trailHeight <- GrowVec.height trail
      incrementCounter counters Propagations trailHeight
      frozenCounters <- exportCounters counters
      return (model, frozenCounters)

-- This is used both for analysis and minimization. For minimization
-- Seen/NotRedundant is to cache results for literals that have been visited.
newtype SeenStatus = SeenStatus Word8
  deriving Eq

pattern Clear, Seen, NotRedundant :: SeenStatus
pattern Clear = SeenStatus 0
pattern Seen = SeenStatus 1
pattern NotRedundant = SeenStatus 2
{-# COMPLETE Clear, Seen, NotRedundant #-}

newtype instance VU.MVector s SeenStatus = MV_SeenStatus (VU.MVector s Word8)
newtype instance VU.Vector    SeenStatus = V_SeenStatus  (VU.Vector Word8)
deriving newtype instance VGM.MVector VUM.MVector SeenStatus
deriving newtype instance VG.Vector   VU.Vector   SeenStatus
instance VU.Unbox SeenStatus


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
  , 'GrowVec.tail
  , 'borrowClause
  , 'forClausesM_
  ]))]
