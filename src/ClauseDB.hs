{-# LANGUAGE RecordWildCards, DerivingStrategies, TypeFamilies #-}
module ClauseDB (
  ClauseDB, ClauseIdx, buildClauseDb, getClauseCount, findUnitClauses,
  borrowClause, isClauseDeleted, deleteClause, learnedClauseCount, noClause,
  addLearnedClause, learnedClauseInfo, liveClauses, clauseDbToList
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
import Data.Maybe
import Data.Primitive.Types
import Data.Int

import Lits


newtype ClauseIdx = ClauseIdx {extractClauseIdx:: Int}
  deriving newtype (Eq, Show, Prim)

newtype instance VU.MVector s ClauseIdx = MV_ClauseIdx (VU.MVector s Int)
newtype instance VU.Vector    ClauseIdx = V_ClauseIdx  (VU.Vector Int)
deriving newtype instance VGM.MVector VU.MVector ClauseIdx
deriving newtype instance VG.Vector   VU.Vector  ClauseIdx
instance VU.Unbox ClauseIdx

noClause :: ClauseIdx
noClause = ClauseIdx (-1)

data ClauseDB s = ClauseDB
  { literals :: !(GrowVec.GrowVec s Lit)
  , starts :: !(GrowVec.GrowVec s Int)
  , originalClauseCount :: !Int
    -- either LBD score or -1 for deleted
  , lbds :: !(GrowVec.GrowVec s Int32)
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
    clause <- borrowClause db (ClauseIdx c)
    VUM.foldr' (:) [] clause

-- may not be retained across addClause
{-# INLINE borrowClause #-}
borrowClause :: (HasCallStack, PrimMonad m) => ClauseDB (PrimState m) -> ClauseIdx -> m (VUM.MVector (PrimState m) Lit)
borrowClause db (ClauseIdx idx) = do
  starts <- GrowVec.borrow (starts db)
  start <- VUM.read starts idx
  end <- VUM.read starts (idx + 1)
  GrowVec.slice start (end - start) (literals db)

{-# INLINE addLearnedClause #-}
addLearnedClause :: PrimMonad m => ClauseDB (PrimState m) -> GrowVec.GrowVec (PrimState m) Lit -> Int -> m ClauseIdx
addLearnedClause db@ClauseDB { .. } clause lbd =  do
  clauseLen <- GrowVec.height clause
  space <- GrowVec.extend literals clauseLen
  clauseVec <- GrowVec.borrow clause
  VUM.copy space clauseVec
  count <- getClauseCount db
  end <- GrowVec.read starts count
  GrowVec.push starts (end + clauseLen)
  GrowVec.push lbds (fromIntegral lbd)
  return (ClauseIdx count)

{-# INLINE deleteClause #-}
deleteClause :: (PrimMonad m) => ClauseDB (PrimState m) -> ClauseIdx -> m ()
deleteClause db (ClauseIdx i) = do
  GrowVec.write (lbds db) i (-1)

{-# INLINE learnedClauseCount #-}
learnedClauseCount :: (PrimMonad m) => ClauseDB (PrimState m) -> m Int
learnedClauseCount db = do
  count <- getClauseCount db
  return $ count - originalClauseCount db

{-# INLINE isClauseDeleted #-}
isClauseDeleted :: (PrimMonad m) => ClauseDB (PrimState m) -> ClauseIdx -> m Bool
isClauseDeleted db (ClauseIdx i) = do
  lbd <- GrowVec.read (lbds db) i
  return $ lbd == -1

{-# INLINE liveClauses #-}
liveClauses :: (PrimMonad m) => ClauseDB (PrimState m) -> m [ClauseIdx]
liveClauses db = do
  count <- getClauseCount db
  filterM (fmap not . isClauseDeleted db) (map ClauseIdx [0..count-1])

{-# INLINE learnedClauseInfo #-}
learnedClauseInfo :: (PrimMonad m) => ClauseDB (PrimState m) -> m [(ClauseIdx, Int, Int)]
learnedClauseInfo db = do
  count <- getClauseCount db
  liveIndices <- filterM (fmap not . isClauseDeleted db) (map ClauseIdx [originalClauseCount db..count-1])
  forM liveIndices $ \i -> do
    lbd <- GrowVec.read (lbds db) (extractClauseIdx i)
    clause <- borrowClause db i
    return (i, fromIntegral lbd, VUM.length clause)
