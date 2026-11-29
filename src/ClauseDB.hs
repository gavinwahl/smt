{-# LANGUAGE RecordWildCards, DerivingStrategies, TypeFamilies #-}
module ClauseDB (
  ClauseDB, ClauseIdx, buildClauseDb, getClauseCount, findUnitClauses,
  addLearnedClause, borrowClause, isClauseDeleted, deleteClause,
  learnedClauseCount, noClause, learnedClauses, clauseDbToList,
  addClause, foldClausesM, forClausesM_, compactDb, clauseGone,
  garbageFrac,
) where

import qualified GrowVec
import qualified Data.Vector.Unboxed.Mutable as VUM
import qualified Data.Vector.Generic.Mutable as VGM
import qualified Data.Vector.Unboxed as VU
import qualified Data.Vector.Generic as VG
import Control.Monad.Primitive
import GHC.Stack
import Control.Monad
import Data.List (nub)
import Data.Primitive.Types
import Data.Primitive.PrimVar
import Data.Int

import Lits
import Utils


newtype ClauseIdx = ClauseIdx Int
  deriving newtype (Eq, Show, Prim, Ord)

newtype instance VU.MVector s ClauseIdx = MV_ClauseIdx (VU.MVector s Int)
newtype instance VU.Vector    ClauseIdx = V_ClauseIdx  (VU.Vector Int)
deriving newtype instance VGM.MVector VU.MVector ClauseIdx
deriving newtype instance VG.Vector   VU.Vector  ClauseIdx
instance VU.Unbox ClauseIdx

data ClauseDB s = ClauseDB
  {
    -- arena stores the clause header: length, then the lbd/delete (-1) tag, then
    -- that many literals before the next clause starts.
    arena :: !(GrowVec.GrowVec s Int32)
  , originalClauseCount :: !Int
  , clauseCountRef :: !(PrimVar s Int)
  , garbageCountRef :: !(PrimVar s Int)
  }

noClause :: ClauseIdx
noClause = ClauseIdx (-1)

clauseGone :: ClauseIdx
clauseGone = ClauseIdx (-2)

headerLen :: Int
headerLen = 2

{-# INLINE buildClauseDb #-}
buildClauseDb :: (PrimMonad m) => [[Lit]] -> m (ClauseDB (PrimState m))
buildClauseDb formula = do
    let originalClauseCount = length formula
    clauseCountRef <- newPrimVar 0
    garbageCountRef <- newPrimVar 0
    arena <- GrowVec.new $ originalClauseCount * 2
    let db = ClauseDB { .. }
    forM_ clauseVecs $ \clause -> do
      mClause <- VU.thaw clause
      addClause db mClause 0
    return db
  where
    -- Remove repeated literals because the watched literals must be different.
    clauseVecs = map (VU.fromList . nub) formula

{-# INLINE getClauseCount #-}
getClauseCount :: (PrimMonad m) => ClauseDB (PrimState m) -> m Int
getClauseCount db = readPrimVar (clauseCountRef db)

findUnitClauses :: (PrimMonad m) => ClauseDB (PrimState m) -> m [(ClauseIdx, Lit)]
findUnitClauses = foldClausesM step []
  where
    step acc idx _ clause
        | VUM.length clause == 1 = do
            first <- VUM.read clause 0
            return $ (idx, first):acc
        | otherwise = return acc

clauseDbToList :: (PrimMonad m) => ClauseDB (PrimState m) -> m [[Lit]]
clauseDbToList db = reverse <$> foldClausesM step [] db
  where step acc _ _ clause = do
          clauseList <- VUM.foldr' (:) [] clause
          return $ clauseList:acc

-- may not be retained across addClause
{-# INLINE borrowClause #-}
borrowClause :: (HasCallStack, PrimMonad m) => ClauseDB (PrimState m) -> ClauseIdx -> m (VUM.MVector (PrimState m) Lit)
borrowClause ClauseDB{..} (ClauseIdx idx) = do
  borrowed <- GrowVec.borrow arena
  len <- VUM.read borrowed idx
  return $ MV_Lit $ VUM.slice (idx + headerLen) (fromIntegral len) borrowed

{-# INLINE addClause #-}
addClause :: PrimMonad m => ClauseDB (PrimState m) -> VUM.MVector (PrimState m) Lit -> Int -> m ClauseIdx
addClause ClauseDB { .. } (MV_Lit clauseVec) lbd =  do
  let clauseLen = VUM.length clauseVec
  clauseStart <- GrowVec.height arena
  GrowVec.push arena (fromIntegral clauseLen)
  GrowVec.push arena (fromIntegral lbd)
  space <- GrowVec.extend arena clauseLen
  VUM.copy space clauseVec
  modifyPrimVar clauseCountRef (+1)
  return (ClauseIdx clauseStart)


{-# INLINE addLearnedClause #-}
addLearnedClause :: PrimMonad m => ClauseDB (PrimState m) -> GrowVec.GrowVec (PrimState m) Lit -> Int -> m ClauseIdx
addLearnedClause db clause lbd = do
  slice <- GrowVec.borrow clause
  addClause db slice lbd


{-# INLINE deleteClause #-}
deleteClause :: (PrimMonad m) => ClauseDB (PrimState m) -> ClauseIdx -> m ()
deleteClause db c@(ClauseIdx i) = do
  alreadyDeleted <- isClauseDeleted db c
  clauseLen <- GrowVec.read (arena db) i
  assert "Can not delete already deleted" $ not alreadyDeleted
  GrowVec.write (arena db) (i + 1) (-1)
  modifyPrimVar (clauseCountRef db) (subtract 1)
  modifyPrimVar (garbageCountRef db) (+(fromIntegral clauseLen + headerLen))

{-# INLINE garbageFrac #-}
garbageFrac :: (PrimMonad m) => ClauseDB (PrimState m) -> m Double
garbageFrac db = do
  garbageCount <- readPrimVar (garbageCountRef db)
  arenaLen <- GrowVec.height (arena db)
  if arenaLen == 0
     then return 0
     else return $ fromIntegral garbageCount / fromIntegral arenaLen

{-# INLINE learnedClauseCount #-}
learnedClauseCount :: (PrimMonad m) => ClauseDB (PrimState m) -> m Int
learnedClauseCount db = do
  count <- getClauseCount db
  return $ count - originalClauseCount db

{-# INLINE isClauseDeleted #-}
isClauseDeleted :: (PrimMonad m) => ClauseDB (PrimState m) -> ClauseIdx -> m Bool
isClauseDeleted db (ClauseIdx i) = do
  lbd <- GrowVec.read (arena db) (i + 1)
  return $ lbd == -1

{-# INLINE foldClausesM #-}
foldClausesM :: PrimMonad m => (b -> ClauseIdx -> Int -> VUM.MVector (PrimState m) Lit -> m b) -> b -> ClauseDB (PrimState m) -> m b
foldClausesM f z ClauseDB{..} = do
    slice <- GrowVec.borrow arena
    loop slice z 0
  where loop !slice !acc !idx
          | idx == VUM.length slice = return acc
          | otherwise = do
              clauseLen <- fromIntegral <$> VUM.read slice idx
              lbd <- fromIntegral <$> VUM.read slice (idx + 1)
              acc' <- if lbd == -1
                         then return acc
                         else f acc (ClauseIdx idx) lbd (MV_Lit $ VUM.slice (idx + headerLen) clauseLen slice)
              loop slice acc' (idx + clauseLen + headerLen)

{-# INLINE forClausesM_ #-}
forClausesM_ :: PrimMonad m => ClauseDB (PrimState m) -> (ClauseIdx -> Int -> VUM.MVector (PrimState m) Lit -> m b) -> m ()
forClausesM_ db f = foldClausesM (\_ a b c -> void (f a b c)) () db

{-# INLINE learnedClauses #-}
learnedClauses :: (PrimMonad m) => ClauseDB (PrimState m) -> m [(ClauseIdx, Int, Int)]
learnedClauses db = snd <$> foldClausesM step (0, []) db
  where step (seen, acc) clauseIdx lbd clause
              | seen < originalClauseCount db = return (seen + 1, acc)
              | otherwise = return (seen + 1, (clauseIdx, lbd, VUM.length clause):acc)

{-# INLINE compactDb #-}
compactDb :: (PrimMonad m) => ClauseDB (PrimState m) -> (ClauseIdx -> ClauseIdx -> VUM.MVector (PrimState m) Lit -> m ()) -> m ()
compactDb ClauseDB{..} movedCB = {-# SCC compactDb #-} do
    slice <- GrowVec.borrow arena
    finalLen <- loop slice 0 0
    GrowVec.truncate arena finalLen
    writePrimVar garbageCountRef 0
  where loop slice wp rp
          | rp == VUM.length slice = return wp
          | otherwise = do
              clauseLen <- VUM.read slice rp
              lbd <- VUM.read slice (rp + 1)
              let advance = fromIntegral clauseLen + headerLen
              wp' <- if lbd == -1
                 then return wp
                 else do
                   let clause = VUM.slice (rp + headerLen) (fromIntegral clauseLen) slice
                   when (wp /= rp) $ do
                     movedCB (ClauseIdx rp) (ClauseIdx wp) (MV_Lit clause)
                     doMove slice wp rp advance
                   return $ wp + advance
              loop slice wp' (rp + advance)
        doMove slice wp rp len = do
          let from = VUM.slice rp len slice
              to = VUM.slice wp len slice
          VUM.move to from
