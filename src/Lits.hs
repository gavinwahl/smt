{-# LANGUAGE DerivingVia #-}

module Lits (
  Lit, Var, fromDimacs, toDimacs, var, neg, sign, positive, VarMap, newVarMap,
  readVarMap, writeVarMap, modifyVarMap, LitMap, newLitMap, atLit, allVars,
  ifoldVarsM', foldLitsM', litMapToList, withSign, varMapToList, forLitsM_,
  litValue, asLits, asInt32s
) where

import Control.Monad.ST
import qualified Data.Vector.Strict as V
import Data.Vector.Primitive.Mutable qualified as VPM
import Data.Primitive.Types
import Int32Stored
import Data.Int
import Data.Bits

-- A variable is a positive Int.
newtype Var = Var Int
  deriving newtype (Eq, Ord, Show)
  deriving Prim via Int32Stored

-- A literal is stored as 2*v for positive and 2*v+1 for negative.
newtype Lit = Lit Int
  deriving newtype (Eq, Ord)
  deriving Prim via Int32Stored
-- These are unboxed and stored as Int32 for memory/cache efficiency, but
-- left as Int for handling because GHC narrows/widens Int32 to Int for
-- any operation on them.

-- | The same elements as literals.
asLits :: VPM.MVector s Int32 -> VPM.MVector s Lit
asLits = VPM.unsafeCast

-- | The same elements as stored.
asInt32s :: VPM.MVector s Lit -> VPM.MVector s Int32
asInt32s = VPM.unsafeCast

instance Show Lit where
  show l = show $ toDimacs l

{-# INLINE fromDimacs #-}
fromDimacs :: Int -> Lit
fromDimacs l = Lit (if l > 0 then 2 * l else 2 * (-l) + 1)

{-# INLINE toDimacs #-}
toDimacs :: Lit -> Int
toDimacs (Lit l) = if even l then l `quot` 2 else negate (l `quot` 2)

{-# INLINE var #-}
var :: Lit -> Var
var (Lit l) = Var (l `unsafeShiftR` 1)

{-# INLINE neg #-}
neg :: Lit -> Lit
neg (Lit l) = Lit (l `xor` 1)

-- 1 for a positive literal, -1 for a negative one.
{-# INLINE sign #-}
sign :: Lit -> Int
sign (Lit l) = 1 - 2 * (l .&. 1)

{-# INLINE positive #-}
positive :: Var -> Lit
positive (Var v) = Lit (2 * v)

withSign :: Var -> Int -> Lit
withSign (Var v) s = Lit (2 * v + ((1 - s) `unsafeShiftR` 1))

-- The value of a literal whose variable has value v (-1, 0, 1).
{-# INLINE litValue #-}
litValue :: Lit -> Int -> Int
litValue (Lit l) v = (v `xor` mask) - mask
  where mask = negate (l .&. 1)   -- 0 for a positive literal, -1 for a negative one

-- A mutable array with one element per variable.
newtype VarMap s a = VarMap (VPM.MVector s a)

{-# INLINE newVarMap #-}
newVarMap :: Prim a => Int -> a -> ST s (VarMap s a)
newVarMap nVars x = VarMap <$> VPM.replicate (nVars + 1) x -- variables start at 1, so slot 0 is unused

{-# INLINE readVarMap #-}
readVarMap :: Prim a => VarMap s a -> Var -> ST s a
readVarMap (VarMap vec) (Var v) = VPM.read vec v

{-# INLINE writeVarMap #-}
writeVarMap :: Prim a => VarMap s a -> Var -> a -> ST s ()
writeVarMap (VarMap vec) (Var v) = VPM.write vec v

{-# INLINE modifyVarMap #-}
modifyVarMap :: Prim a => VarMap s a -> (a -> a) -> Var -> ST s ()
modifyVarMap (VarMap vec) f (Var v) = VPM.modify vec f v

{-# INLINE allVars #-}
allVars :: Int -> [Var]
allVars nVars = map Var [1..nVars]

{-# INLINE ifoldVarsM' #-}
ifoldVarsM' :: Prim a => (b -> Var -> a -> ST s b) -> b -> VarMap s a -> ST s b
ifoldVarsM' f b (VarMap vec) = VPM.ifoldM' (\acc i x -> f acc (Var (i + 1)) x) b (VPM.drop 1 vec)

varMapToList :: Prim a => VarMap s a -> ST s [a]
varMapToList (VarMap vec) = VPM.foldr (:) [] vec

-- An immutable array with one element per literal.
newtype LitMap a = LitMap (V.Vector a)

{-# INLINE newLitMap #-}
newLitMap :: Monad m => Int -> m a -> m (LitMap a)
newLitMap nVars x = LitMap <$> V.replicateM (2 * nVars + 2) x -- litIndex starts at 2

{-# INLINE atLit #-}
atLit :: LitMap a -> Lit -> a
atLit (LitMap vec) lit = vec V.! litIndex lit

{-# INLINE litIndex #-}
litIndex :: Lit -> Int
litIndex (Lit l) = l

{-# INLINE foldLitsM' #-}
foldLitsM' :: (Monad m) => (a -> b -> m a) -> a -> LitMap b -> m a
foldLitsM' f b (LitMap vec) = V.foldM' f b vec

{-# INLINE forLitsM_ #-}
forLitsM_ :: (Monad m) => LitMap a -> (a -> m b) -> m ()
forLitsM_ (LitMap vec) = V.forM_ vec

litMapToList :: LitMap a -> [a]
litMapToList (LitMap vec) = V.toList vec
