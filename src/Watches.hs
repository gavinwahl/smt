{-# LANGUAGE RecordWildCards #-}
module Watches (
  Watches, new, push, filterM, filterAllM, replaceClause, toList, forM_, watchedCount
) where

import Data.Primitive.PrimArray
import Data.Primitive.Unlifted.Array
import Control.Monad.Primitive
import Data.Primitive.ByteArray
import Data.Int (Int32)
import Data.Vector.Primitive.Mutable qualified as VPM

import Lits
import ClauseDB (ClauseIdx)


data Watches s = Watches
  { watches :: !(MutableUnliftedArray s (MutablePrimArray s ClauseIdx))
  , lengths :: !(MutablePrimArray s Int32)
  }

{-# INLINEABLE new #-}
new :: (PrimMonad m) => Int -> m (Watches (PrimState m))
new nVars = do
  let indexBound = litIndexBound nVars
  -- A zero-length array is shared as the initial value for all slots. It is
  -- always replaced with a grown array before being written to.
  empty <- newPrimArray 0
  watches <- newUnliftedArray indexBound empty
  lengths <- newPrimArray indexBound
  setPrimArray lengths 0 indexBound 0
  return Watches {..}

{-# INLINE push #-}
push :: (PrimMonad m) => Watches (PrimState m) -> Lit -> ClauseIdx -> m ()
push w@Watches {..} lit clause = do
  let slot = litIndex lit
  len <- fromIntegral <$> readPrimArray lengths slot
  arr' <- readUnliftedArray watches slot
  cap <- getSizeofMutablePrimArray arr'
  arr <- if len == cap
           then grow w slot
           else return arr'
  writePrimArray arr len clause
  writePrimArray lengths slot (fromIntegral len + 1)

{-# INLINEABLE grow #-}
grow :: (PrimMonad m) => Watches (PrimState m) -> Int -> m (MutablePrimArray (PrimState m) ClauseIdx)
grow Watches { watches } slot = do
  arr <- readUnliftedArray watches slot
  cap <- getSizeofMutablePrimArray arr
  grown <- newPrimArray (cap + max 4 cap)
  copyMutablePrimArray grown 0 arr 0 cap
  writeUnliftedArray watches slot grown
  return grown

{-# INLINE borrow #-}
borrow :: (PrimMonad m) => Watches (PrimState m) -> Lit -> m (VPM.MVector (PrimState m) ClauseIdx)
borrow w lit = borrow_ w (litIndex lit)

{-# INLINE borrow_ #-}
borrow_ :: (PrimMonad m) => Watches (PrimState m) -> Int -> m (VPM.MVector (PrimState m) ClauseIdx)
borrow_ Watches {..} slot = do
  MutablePrimArray arr <- readUnliftedArray watches slot
  len <- readPrimArray lengths slot
  return $ VPM.MVector 0 (fromIntegral len) (MutableByteArray arr)

-- | In-place filter of a literal's watch list.
-- The predicate must not push to the list being filtered.
{-# INLINE filterM #-}
filterM :: (PrimMonad m) => (ClauseIdx -> m Bool) -> Watches (PrimState m) -> Lit -> m ()
filterM keep w lit = filterAt keep w (litIndex lit)

{-# INLINE filterAt #-}
filterAt :: (PrimMonad m) => (ClauseIdx -> m Bool) -> Watches (PrimState m) -> Int -> m ()
filterAt keep w@Watches {..} slot = do
  live <- borrow_ w slot
  let step wp clause = do
        kept <- keep clause
        if kept
          then do
            VPM.write live wp clause
            return (wp + 1)
          else
            return wp
  wp <- VPM.foldM' step 0 live
  writePrimArray lengths slot (fromIntegral wp)

-- | In-place filter of every list.
-- The predicate must not push to the list being filtered.
{-# INLINE filterAllM #-}
filterAllM :: (PrimMonad m) => (ClauseIdx -> m Bool) -> Watches (PrimState m) -> m ()
filterAllM keep w@Watches { watches } = go 0
  where go n | n == sizeofMutableUnliftedArray watches = return ()
             | otherwise = filterAt keep w n >> go (n + 1)

-- | Replace the lit's watch of old with replacement
{-# INLINE replaceClause #-}
replaceClause :: (PrimMonad m) => Watches (PrimState m) -> Lit -> ClauseIdx -> ClauseIdx -> m ()
replaceClause w lit old replacement = go 0 =<< borrow w lit
  where go n watch | n == VPM.length watch = error "replaced clause not found"
                   | otherwise = do
                        val <- VPM.read watch n
                        if val == old
                          then VPM.write watch n replacement
                          else go (n + 1) watch

forM_ :: (PrimMonad m) => Watches (PrimState m) -> (VPM.MVector (PrimState m) ClauseIdx -> m ()) -> m ()
forM_ w@Watches {..} f = go 0
  where go n | n == sizeofMutableUnliftedArray watches = return ()
             | otherwise = do
                  f =<< borrow_ w n
                  go (n + 1)

toList :: (PrimMonad m) => Watches (PrimState m) -> Lit -> m [ClauseIdx]
toList w lit = VPM.foldr (:) [] =<< borrow w lit

watchedCount :: (PrimMonad m) => Watches (PrimState m) -> m Int
watchedCount Watches {..} = go 0 0
  where go acc n | n == sizeofMutableUnliftedArray watches = return acc
                 | otherwise = do
                      len <- fromIntegral <$> readPrimArray lengths n
                      go (acc + len) (n + 1)
