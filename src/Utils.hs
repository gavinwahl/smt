module Utils where

import Data.Primitive.PrimVar
import Data.Primitive.Types
import Control.Monad.Primitive
import Control.Monad
import qualified Data.Vector.Unboxed.Mutable as VUM
import GHC.Stack
import Data.Bits (countLeadingZeros, finiteBitSize, shiftL)


{-# INLINE assert #-}
assert :: (HasCallStack, Show a, Monad m) => a -> Bool -> m ()
assert reason cond = unless cond (error $ show reason)

{-# INLINE vectorAllM #-}
vectorAllM :: (PrimMonad m, VUM.Unbox a) => (a -> m Bool) -> VUM.MVector (PrimState m) a -> m Bool
vectorAllM predicate vector = loop (VUM.length vector)
  where
    loop 0 = return True
    loop n = do
      satisfied <- predicate =<< VUM.read vector (n - 1)
      if satisfied
        then loop (n - 1)
        else return False

{-# INLINE modifyAndReadPrimVar #-}
modifyAndReadPrimVar :: (Prim a, PrimMonad m) => PrimVar (PrimState m) a -> (a -> a) -> m a
modifyAndReadPrimVar ref f = do
  x <- readPrimVar ref
  let newVal = f x
  writePrimVar ref newVal
  return newVal

lubyAt :: Int -> Int
lubyAt i
  | i <= 0    = error "Index must be >= 1"
  | i == full = 1 `shiftL` (k - 1)
  | otherwise = lubyAt (i - (1 `shiftL` (k - 1)) + 1)
  where
    -- k is the smallest integer such that 2^k - 1 >= i
    k    = finiteBitSize i - countLeadingZeros i
    full = (1 `shiftL` k) - 1
