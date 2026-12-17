{-# LANGUAGE MagicHash #-}
{-# LANGUAGE UnboxedTuples #-}
module Int32Stored (Int32Stored (..)) where

-- newtypes of Int stored as Int32

import Data.Int (Int32)
import Data.Primitive.Types (Prim (..))
import Data.Proxy (Proxy (..))

-- | An Int that arrays store in 4 bytes. Values outside the Int32 range are truncated.
newtype Int32Stored = Int32Stored Int

narrow :: Int32Stored -> Int32
narrow (Int32Stored x) = fromIntegral x
{-# INLINE narrow #-}

widen :: Int32 -> Int32Stored
widen x = Int32Stored (fromIntegral x)
{-# INLINE widen #-}

instance Prim Int32Stored where
  sizeOfType# _ = sizeOfType# (Proxy :: Proxy Int32)
  alignmentOfType# _ = alignmentOfType# (Proxy :: Proxy Int32)
  indexByteArray# arr i = widen (indexByteArray# arr i)
  readByteArray# arr i s = case readByteArray# arr i s of (# s', x #) -> (# s', widen x #)
  writeByteArray# arr i x = writeByteArray# arr i (narrow x)
  setByteArray# arr i n x = setByteArray# arr i n (narrow x)
  indexOffAddr# addr i = widen (indexOffAddr# addr i)
  readOffAddr# addr i s = case readOffAddr# addr i s of (# s', x #) -> (# s', widen x #)
  writeOffAddr# addr i x = writeOffAddr# addr i (narrow x)
  setOffAddr# addr i n x = setOffAddr# addr i n (narrow x)
  {-# INLINE sizeOfType# #-}
  {-# INLINE alignmentOfType# #-}
  {-# INLINE indexByteArray# #-}
  {-# INLINE readByteArray# #-}
  {-# INLINE writeByteArray# #-}
  {-# INLINE setByteArray# #-}
  {-# INLINE indexOffAddr# #-}
  {-# INLINE readOffAddr# #-}
  {-# INLINE writeOffAddr# #-}
  {-# INLINE setOffAddr# #-}
