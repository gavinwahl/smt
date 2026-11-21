{-# LANGUAGE RecordWildCards #-}

module GrowVec (
  new, push, pop, height, clear, toList, read, fromVec,
  slice, forM_, foldM', replicate, modify, GrowVec
) where

import Prelude hiding (length, read, replicate)
import Data.Primitive.PrimVar
import Data.Primitive.MutVar
import Control.Monad.Primitive
import Control.Monad (when)
import qualified Data.Vector.Unboxed as VU
import qualified Data.Vector.Unboxed.Mutable as VUM


data GrowVec s a = GrowVec
  { items :: MutVar s (VUM.MVector s a)
  , size :: PrimVar s Int
  }

new :: (PrimMonad m, VUM.Unbox a) => Int -> m (GrowVec (PrimState m) a)
new capacity = do
  items <- newMutVar =<< VUM.new capacity
  size <- newPrimVar 0
  return $ GrowVec { items, size }

{-# INLINE push #-}
push :: (PrimMonad m, VUM.Unbox a) => GrowVec (PrimState m) a -> a -> m ()
push stack x = do
  sz <- readPrimVar (size stack)
  vec' <- readMutVar $ items stack
  vec <- if sz == VUM.length vec'
          then grow stack
          else return vec'
  VUM.write vec sz x
  writePrimVar (size stack) (sz + 1)

{-# NOINLINE grow #-}
grow :: (PrimMonad m, VUM.Unbox a) => GrowVec (PrimState m) a -> m (VUM.MVector (PrimState m) a)
grow stack = do
  vec <- readMutVar $ items stack
  sz <- readPrimVar (size stack)
  grown <- VUM.grow vec (max 1 sz)
  writeMutVar (items stack) grown
  return grown

{-# INLINABLE pop #-}
pop :: (PrimMonad m, VUM.Unbox a) => GrowVec (PrimState m) a -> m (Maybe a)
pop stack = do
  sz <- readPrimVar (size stack)
  if sz == 0
    then return Nothing
    else do
      let newSize = sz - 1
      vec <- readMutVar $ items stack
      x <- VUM.unsafeRead vec newSize
      writePrimVar (size stack) newSize
      return (Just x)

{-# INLINABLE height #-}
height :: (PrimMonad m) => GrowVec (PrimState m) a -> m Int
height stack = readPrimVar (size stack)

{-# INLINABLE clear #-}
clear :: PrimMonad m => GrowVec (PrimState m) a -> m ()
clear stack = writePrimVar (size stack) 0

{-# INLINEABLE toList #-}
toList :: PrimMonad m => VUM.Unbox a => GrowVec (PrimState m) a -> m [a]
toList stack = do
  sz <- readPrimVar (size stack)
  vec <- readMutVar $ items stack
  VUM.foldr (:) [] (VUM.slice 0 sz vec)

{-# INLINABLE read #-}
read :: (PrimMonad m, VUM.Unbox a) => GrowVec (PrimState m) a -> Int -> m a
read stack idx = do
  vec <- readMutVar $ items stack
  sz <- readPrimVar $ size stack
  when (idx >= sz || idx < 0) $ reportError $ "read index " ++ show idx ++ "out of bounds: " ++ show sz
  VUM.unsafeRead vec idx

{-# INLINEABLE fromVec #-}
fromVec :: (PrimMonad m, VUM.Unbox a) => VU.Vector a -> m (GrowVec (PrimState m) a)
fromVec vec = do
  items <- newMutVar =<< VU.thaw vec
  size <- newPrimVar $ VU.length vec
  return $ GrowVec { .. }

{-# INLINABLE slice #-}
slice :: (PrimMonad m, VUM.Unbox a) => Int -> Int -> GrowVec (PrimState m) a -> m (VUM.MVector (PrimState m) a)
slice start length stack = do
  vec <- readMutVar $ items stack
  return $ VUM.slice start length vec

{-# INLINE forM_ #-}
forM_ :: (PrimMonad m, VUM.Unbox a) => GrowVec (PrimState m) a -> (a -> m b) -> m ()
forM_ stack f = do
  sz <- readPrimVar (size stack)
  vec <- readMutVar (items stack)
  VUM.forM_ (VUM.slice 0 sz vec) f

{-# INLINE foldM' #-}
foldM' :: (PrimMonad m, VUM.Unbox a) => (b -> a -> m b) -> b -> GrowVec (PrimState m) a -> m b
foldM' f b stack = do
  sz <- readPrimVar (size stack)
  vec <- readMutVar (items stack)
  VUM.foldM' f b (VUM.slice 0 sz vec)

{-# INLINABLE replicate #-}
replicate :: (PrimMonad m, VUM.Unbox a) => Int -> a -> m (GrowVec (PrimState m) a)
replicate n x = do
  items <- newMutVar =<< VUM.replicate n x
  size <- newPrimVar n
  return $ GrowVec { items, size }

{-# INLINABLE modify #-}
modify :: (PrimMonad m, VUM.Unbox a) => GrowVec (PrimState m) a -> (a -> a) -> Int -> m ()
modify stack f idx = do
  vec <- readMutVar (items stack)
  sz <- readPrimVar (size stack)
  when (idx >= sz || idx < 0) $ reportError $ "modify index " ++ show idx ++ "out of bounds: " ++ show sz
  VUM.unsafeModify vec f idx

{-# NOINLINE reportError #-}
reportError :: String -> a
reportError = error
