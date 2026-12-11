{-# LANGUAGE RecordWildCards #-}
module MovingAverage where

import Control.Monad.Primitive
import Data.Primitive.PrimVar


-- Bias corrected exponential moving average, as described in
-- https://arxiv.org/pdf/1412.6980
data MovingAverage s = MovingAverage
   { alpha :: !Double
   , biased :: !(PrimVar s Double)
   , decay :: !(PrimVar s Double)
   }

new :: (PrimMonad m) => Double -> m (MovingAverage (PrimState m))
new window = do
   let alpha = 1/window
   biased <- newPrimVar 0
   decay <- newPrimVar 1
   return MovingAverage {..}

{-# INLINE read #-}
read :: (PrimMonad m) => MovingAverage (PrimState m) -> m Double
read MovingAverage {..} = do
   biased' <- readPrimVar biased
   decay' <- readPrimVar decay
   return $ biased' / (1 - decay')

{-# INLINE update #-}
update :: (PrimMonad m) => MovingAverage (PrimState m) -> Double -> m ()
update MovingAverage {..} x = do
   modifyPrimVar biased (\biased' -> biased' + alpha * (x - biased'))
   modifyPrimVar decay (\decay' -> decay' * (1 - alpha))
