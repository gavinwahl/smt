module GrowVec (
  new, push, pop, height, clear, toList, read, slice, forM_, foldM',
  replicate, modify, filterM, ifilterM, fromList, truncate, swap, borrow,
  write, extend, tail, GrowVec
) where

import Prelude hiding (length, read, replicate, truncate, tail)
import Data.Primitive.PrimVar
import Data.Primitive.ByteArray
import Data.Primitive.Unlifted.MutVar
import Data.Primitive.PrimArray
import Data.Primitive.Types
import Control.Monad.Primitive
import Control.Monad (when)
import Data.Vector.Primitive.Mutable qualified as VPM
import GHC.Stack


data GrowVec s a = GrowVec
  { items :: !(UnliftedMutVar s (MutablePrimArray s a))
  , size :: !(PrimVar s Int)
  }

{-# INLINEABLE new #-}
new :: (PrimMonad m, Prim a) => Int -> m (GrowVec (PrimState m) a)
new capacity = do
  items <- newUnliftedMutVar =<< newPrimArray capacity
  size <- newPrimVar 0
  return $ GrowVec { items, size }

{-# INLINE push #-}
push :: (PrimMonad m, Prim a) => GrowVec (PrimState m) a -> a -> m ()
push stack x = do
  sz <- readPrimVar (size stack)
  arr' <- readUnliftedMutVar $ items stack
  capacity <- getSizeofMutablePrimArray arr'
  arr <- if sz == capacity
          then grow stack 1
          else return arr'
  writePrimArray arr sz x
  writePrimVar (size stack) (sz + 1)

{-# INLINEABLE grow #-}
grow :: (PrimMonad m, Prim a) => GrowVec (PrimState m) a -> Int -> m (MutablePrimArray (PrimState m) a)
grow stack extra = do
  arr <- readUnliftedMutVar $ items stack
  sz <- readPrimVar (size stack)
  grown <- newPrimArray (sz + max extra sz)
  copyMutablePrimArray grown 0 arr 0 sz
  writeUnliftedMutVar (items stack) grown
  return grown

{-# INLINE pop #-}
pop :: (PrimMonad m, Prim a) => GrowVec (PrimState m) a -> m (Maybe a)
pop stack = do
  sz <- readPrimVar (size stack)
  if sz == 0
    then return Nothing
    else do
      let newSize = sz - 1
      arr <- readUnliftedMutVar $ items stack
      x <- readPrimArray arr newSize
      writePrimVar (size stack) newSize
      return (Just x)

{-# INLINE height #-}
height :: (PrimMonad m) => GrowVec (PrimState m) a -> m Int
height stack = readPrimVar (size stack)

{-# INLINE clear #-}
clear :: PrimMonad m => GrowVec (PrimState m) a -> m ()
clear stack = writePrimVar (size stack) 0

{-# INLINE toList #-}
toList :: (PrimMonad m, Prim a) => GrowVec (PrimState m) a -> m [a]
toList stack = do
  VPM.foldr (:) [] =<< borrow stack

{-# INLINE read #-}
read :: (HasCallStack, PrimMonad m, Prim a) => GrowVec (PrimState m) a -> Int -> m a
read stack idx = do
  live <- borrow stack
  VPM.read live idx

{-# INLINE slice #-}
slice :: (PrimMonad m, Prim a) => Int -> Int -> GrowVec (PrimState m) a -> m (VPM.MVector (PrimState m) a)
slice start length stack = do
  live <- borrow stack
  return $ VPM.slice start length live

{-# INLINE forM_ #-}
forM_ :: (PrimMonad m, Prim a) => GrowVec (PrimState m) a -> (a -> m b) -> m ()
forM_ stack f = do
  live <- borrow stack
  VPM.forM_ live f

{-# INLINE foldM' #-}
foldM' :: (PrimMonad m, Prim a) => (b -> a -> m b) -> b -> GrowVec (PrimState m) a -> m b
foldM' f b stack = do
  VPM.foldM' f b =<< borrow stack

{-# INLINE replicate #-}
replicate :: (PrimMonad m, Prim a) => Int -> a -> m (GrowVec (PrimState m) a)
replicate n x = do
  arr <- newPrimArray n
  setPrimArray arr 0 n x
  items <- newUnliftedMutVar arr
  size <- newPrimVar n
  return $ GrowVec { items, size }

{-# INLINE modify #-}
modify :: (PrimMonad m, Prim a) => GrowVec (PrimState m) a -> (a -> a) -> Int -> m ()
modify stack f idx = do
  live <- borrow stack
  VPM.modify live f idx

-- | In-place filter.
{-# INLINE filterM #-}
filterM :: (PrimMonad m, Prim a) => (a -> m Bool) -> GrowVec (PrimState m) a -> m ()
filterM f = GrowVec.ifilterM (\_ val -> f val)

-- | In-place filter, predicate passed index then value
{-# INLINE ifilterM #-}
ifilterM :: (PrimMonad m, Prim a) => (Int -> a -> m Bool) -> GrowVec (PrimState m) a -> m ()
ifilterM f stack = do
    live <- borrow stack
    let step wp index val = do
          satisfied <- f index val
          if satisfied
             then do
               VPM.write live wp val
               return (wp + 1)
            else
               return wp
    wp <- VPM.ifoldM' step 0 live
    writePrimVar (size stack) wp

{-# INLINE fromList #-}
fromList :: (PrimMonad m, Prim a) => [a] -> m (GrowVec (PrimState m) a)
fromList xs = do
  let frozen = primArrayFromList xs
      n = sizeofPrimArray frozen
  arr <- thawPrimArray frozen 0 n
  items <- newUnliftedMutVar arr
  size <- newPrimVar n
  return $ GrowVec { items, size }

{-# INLINE borrow #-}
borrow :: (PrimMonad m) => GrowVec (PrimState m) a -> m (VPM.MVector (PrimState m) a)
borrow stack = do
  MutablePrimArray arr <- readUnliftedMutVar $ items stack
  sz <- readPrimVar $ size stack
  return $ VPM.MVector 0 sz (MutableByteArray arr)

{-# INLINE truncate #-}
truncate :: (HasCallStack, PrimMonad m) => GrowVec (PrimState m) a -> Int -> m ()
truncate stack newSize = do
  sz <- readPrimVar (size stack)
  when (newSize > sz) $ reportError "truncate cannot grow a GrowVec"
  writePrimVar (size stack) newSize

{-# INLINE swap #-}
swap :: (PrimMonad m, Prim a) => GrowVec (PrimState m) a -> Int -> Int -> m ()
swap stack a b = do
  live <- borrow stack
  VPM.swap live a b

{-# INLINE write #-}
write :: (PrimMonad m, Prim a) => GrowVec (PrimState m) a -> Int -> a -> m ()
write stack idx val = do
  live <- borrow stack
  VPM.write live idx val

-- Allocate some space at the end and return a slice of it. Must not be
-- retained across growth.
{-# INLINE extend #-}
extend :: (HasCallStack, PrimMonad m, Prim a) => GrowVec (PrimState m) a -> Int -> m (VPM.MVector (PrimState m) a)
extend stack len = do
  sz <- readPrimVar (size stack)
  let newLen = len + sz
  arr' <- readUnliftedMutVar $ items stack
  capacity <- getSizeofMutablePrimArray arr'
  MutablePrimArray arr <- if newLen > capacity
                            then grow stack len
                            else return arr'
  writePrimVar (size stack) newLen
  return $ VPM.MVector sz len (MutableByteArray arr)

-- A slice of elements but the first. Must not be retained across growth.
{-# INLINE tail #-}
tail :: (PrimMonad m, Prim a) => GrowVec (PrimState m) a -> m (VPM.MVector (PrimState m) a)
tail stack = do
  sz <- readPrimVar $ size stack
  when (sz < 1) $ reportError "tail of empty GrowVec"
  live <- borrow stack
  return $ VPM.unsafeSlice 1 (sz - 1) live

{-# NOINLINE reportError #-}
reportError :: HasCallStack => String -> a
reportError = error
