{-# LANGUAGE RecordWildCards #-}

module GrowVec (
  new, push, pop, height, clear, toList, read, fromVec, slice, forM_, foldM',
  replicate, modify, filterM, ifilterM, fromList, truncate, swap, borrow,
  write, extend, tail, GrowVec
) where

import Prelude hiding (length, read, replicate, truncate, tail)
import Data.Primitive.PrimVar
import Data.Primitive.MutVar
import Control.Monad.Primitive
import Control.Monad (when)
import qualified Data.Vector.Unboxed as VU
import qualified Data.Vector.Unboxed.Mutable as VUM
import GHC.Stack


data GrowVec s a = GrowVec
  { items :: !(MutVar s (VUM.MVector s a))
  , size :: !(PrimVar s Int)
  }

{-# INLINEABLE new #-}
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
          then grow stack 1
          else return vec'
  VUM.write vec sz x
  writePrimVar (size stack) (sz + 1)

{-# NOINLINE grow #-}
grow :: (PrimMonad m, VUM.Unbox a) => GrowVec (PrimState m) a -> Int -> m (VUM.MVector (PrimState m) a)
grow stack extra = do
  vec <- readMutVar $ items stack
  sz <- readPrimVar (size stack)
  grown <- VUM.grow vec (max extra sz)
  writeMutVar (items stack) grown
  return grown

{-# INLINE pop #-}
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

{-# INLINE height #-}
height :: (PrimMonad m) => GrowVec (PrimState m) a -> m Int
height stack = readPrimVar (size stack)

{-# INLINE clear #-}
clear :: PrimMonad m => GrowVec (PrimState m) a -> m ()
clear stack = writePrimVar (size stack) 0

{-# INLINE toList #-}
toList :: PrimMonad m => VUM.Unbox a => GrowVec (PrimState m) a -> m [a]
toList stack = do
  VUM.foldr (:) [] =<< borrow stack

{-# INLINE read #-}
read :: (HasCallStack, PrimMonad m, VUM.Unbox a) => GrowVec (PrimState m) a -> Int -> m a
read stack idx = do
  live <- borrow stack
  VUM.read live idx

{-# INLINE fromVec #-}
fromVec :: (PrimMonad m, VUM.Unbox a) => VU.Vector a -> m (GrowVec (PrimState m) a)
fromVec vec = do
  items <- newMutVar =<< VU.thaw vec
  size <- newPrimVar $ VU.length vec
  return $ GrowVec { .. }

{-# INLINE slice #-}
slice :: (PrimMonad m, VUM.Unbox a) => Int -> Int -> GrowVec (PrimState m) a -> m (VUM.MVector (PrimState m) a)
slice start length stack = do
  live <- borrow stack
  return $ VUM.slice start length live

{-# INLINE forM_ #-}
forM_ :: (PrimMonad m, VUM.Unbox a) => GrowVec (PrimState m) a -> (a -> m b) -> m ()
forM_ stack f = do
  live <- borrow stack
  VUM.forM_ live f

{-# INLINE foldM' #-}
foldM' :: (PrimMonad m, VUM.Unbox a) => (b -> a -> m b) -> b -> GrowVec (PrimState m) a -> m b
foldM' f b stack = do
  VUM.foldM' f b =<< borrow stack

{-# INLINE replicate #-}
replicate :: (PrimMonad m, VUM.Unbox a) => Int -> a -> m (GrowVec (PrimState m) a)
replicate n x = do
  items <- newMutVar =<< VUM.replicate n x
  size <- newPrimVar n
  return $ GrowVec { items, size }

{-# INLINE modify #-}
modify :: (PrimMonad m, VUM.Unbox a) => GrowVec (PrimState m) a -> (a -> a) -> Int -> m ()
modify stack f idx = do
  live <- borrow stack
  VUM.modify live f idx

-- | In-place filter.
{-# INLINE filterM #-}
filterM :: (PrimMonad m, VUM.Unbox a) => (a -> m Bool) -> GrowVec (PrimState m) a -> m ()
filterM f = GrowVec.ifilterM (\_ val -> f val)

-- | In-place filter, predicate passed index then value
{-# INLINE ifilterM #-}
ifilterM :: (PrimMonad m, VUM.Unbox a) => (Int -> a -> m Bool) -> GrowVec (PrimState m) a -> m ()
ifilterM f stack = do
    live <- borrow stack
    let step wp index val = do
          satisfied <- f index val
          if satisfied
             then do
               VUM.write live wp val
               return (wp + 1)
            else
               return wp
    wp <- VUM.ifoldM' step 0 live
    writePrimVar (size stack) wp

{-# INLINE fromList #-}
fromList :: (PrimMonad m, VUM.Unbox a) => [a] -> m (GrowVec (PrimState m) a)
fromList xs = do
  vec <- VU.unsafeThaw $ VU.fromList xs
  items <- newMutVar vec
  size <- newPrimVar $ VUM.length vec
  return $ GrowVec { items, size }

{-# INLINE borrow #-}
borrow :: (PrimMonad m, VUM.Unbox a) => GrowVec (PrimState m) a -> m (VUM.MVector (PrimState m) a)
borrow stack = do
  vec <- readMutVar $ items stack
  sz <- readPrimVar $ size stack
  return $ VUM.unsafeSlice 0 sz vec

{-# INLINE truncate #-}
truncate :: (HasCallStack, PrimMonad m) => GrowVec (PrimState m) a -> Int -> m ()
truncate stack newSize = do
  sz <- readPrimVar (size stack)
  when (newSize > sz) $ reportError "truncate cannot grow a GrowVec"
  writePrimVar (size stack) newSize

{-# INLINE swap #-}
swap :: (PrimMonad m, VUM.Unbox a) => GrowVec (PrimState m) a -> Int -> Int -> m ()
swap stack a b = do
  live <- borrow stack
  VUM.swap live a b

{-# INLINE write #-}
write :: (PrimMonad m, VUM.Unbox a) => GrowVec (PrimState m) a -> Int -> a -> m ()
write stack idx val = do
  live <- borrow stack
  VUM.write live idx val

-- Allocate some space at the end and return a slice of it. Must not be
-- retained across growth.
{-# INLINE extend #-}
extend :: (HasCallStack, PrimMonad m, VUM.Unbox a) => GrowVec (PrimState m) a -> Int -> m (VUM.MVector (PrimState m) a)
extend stack len = do
  sz <- readPrimVar (size stack)
  let newLen = len + sz
  vec' <- readMutVar $ items stack
  vec <- if newLen > VUM.length vec'
          then grow stack len
          else return vec'
  writePrimVar (size stack) newLen
  return $ VUM.slice sz len vec

-- A slice of elements but the first. Must not be retained across growth.
{-# INLINE tail #-}
tail :: (PrimMonad m, VUM.Unbox a) => GrowVec (PrimState m) a -> m (VUM.MVector (PrimState m) a)
tail stack = do
  vec <- readMutVar $ items stack
  sz <- readPrimVar $ size stack
  when (sz < 1) $ reportError "tail of empty GrowVec"
  return $ VUM.unsafeSlice 1 (sz - 1) vec

{-# NOINLINE reportError #-}
reportError :: HasCallStack => String -> a
reportError = error
