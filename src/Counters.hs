module Counters (
    Counter(..), Counters, makeCounters, getCounter, incrementCounter,
    exportCounters, incrementAndReadCounter
) where

import qualified Data.Vector.Unboxed.Mutable as VUM
import Control.Monad
import Control.Monad.Primitive

data Counter = Restarts | Prunes | Compactions | Conflicts | Decisions | Propagations | LearnedLiterals | MinimizedLearnedLiterals | RestartUndoneLiterals
  deriving (Enum, Bounded, Show)

newtype Counters s = Counters (VUM.MVector s Int)

{-# INLINE makeCounters #-}
makeCounters :: (PrimMonad m) => m (Counters (PrimState m))
makeCounters = Counters <$> VUM.replicate (1 + fromEnum (maxBound::Counter)) 0

{-# INLINE getCounter #-}
getCounter :: (PrimMonad m) => Counters (PrimState m) -> Counter -> m Int
getCounter (Counters vec) counter = VUM.read vec (fromEnum counter)

{-# INLINE setCounter #-}
setCounter :: (PrimMonad m) => Counters (PrimState m) -> Counter -> Int -> m ()
setCounter (Counters vec) counter = VUM.write vec (fromEnum counter)

{-# INLINE incrementCounter #-}
incrementCounter :: (PrimMonad m) => Counters (PrimState m) -> Counter -> Int -> m ()
incrementCounter (Counters vec) counter by = VUM.modify vec (+by) (fromEnum counter)

{-# INLINE incrementAndReadCounter #-}
incrementAndReadCounter :: (PrimMonad m) => Counters (PrimState m) -> Counter -> Int -> m Int
incrementAndReadCounter counters counter by = do
  x <- getCounter counters counter
  let newVal = x + by
  setCounter counters counter newVal
  return newVal

exportCounters :: (PrimMonad m) => Counters (PrimState m) -> m [(Counter, Int)]
exportCounters counters = forM [minBound..maxBound] $ \counter -> do
                              val <- getCounter counters counter
                              return (counter, val)
