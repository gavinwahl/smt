{-# LANGUAGE DerivingVia, TypeFamilies #-}

module Lits (
  Lit, Var, fromDimacs, toDimacs, var, neg, sign, positive, VarMap, newVarMap,
  readVarMap, writeVarMap, modifyVarMap, LitMap, newLitMap, atLit, allVars,
  ifoldVarsM', foldLitsM', litMapToList, withSign, varMapToList, forLitsM_,
  litValue, VU.MVector(MV_Lit)
) where

import Control.Monad.ST
import qualified Data.Vector.Generic as VG
import qualified Data.Vector.Generic.Mutable as VGM
import qualified Data.Vector.Strict as V
import qualified Data.Vector.Unboxed as VU
import qualified Data.Vector.Unboxed.Mutable as VUM
import Data.Int
import Data.Bits

-- A variable is a positive Int.
newtype Var = Var Int
  deriving newtype (Eq, Ord, Show)
  deriving (VU.Unbox, VGM.MVector VU.MVector, VG.Vector VU.Vector)
    via VU.As Var Int32

-- A literal is stored as 2*v for positive and 2*v+1 for negative.
newtype Lit = Lit Int
  deriving newtype (Eq, Ord)
  deriving (VU.Unbox, VGM.MVector VU.MVector, VG.Vector VU.Vector)
    via VU.As Lit Int32

instance Show Lit where
  show l = show $ toDimacs l

-- These are unboxed and stored as Int32 for memory/cache efficiency, but left
-- as Int for handling because GHC narrows/widens Int32 to Int for any
-- operation on them.
instance VU.IsoUnbox Lit Int32 where
  {-# INLINE toURepr #-}
  toURepr (Lit l) = fromIntegral l
  {-# INLINE fromURepr #-}
  fromURepr l = Lit $ fromIntegral l

instance VU.IsoUnbox Var Int32 where
  {-# INLINE toURepr #-}
  toURepr (Var v) = fromIntegral v
  {-# INLINE fromURepr #-}
  fromURepr v = Var $ fromIntegral v

newtype instance VU.MVector s Lit = MV_Lit (VU.MVector s Int32)
newtype instance VU.Vector    Lit = V_Lit  (VU.Vector Int32)

newtype instance VU.MVector s Var = MV_Var (VU.MVector s Int32)
newtype instance VU.Vector    Var = V_Var  (VU.Vector Int32)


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
newtype VarMap s a = VarMap (VUM.MVector s a)

{-# INLINE newVarMap #-}
newVarMap :: VUM.Unbox a => Int -> a -> ST s (VarMap s a)
newVarMap nVars x = VarMap <$> VUM.replicate (nVars + 1) x -- variables start at 1, so slot 0 is unused

{-# INLINE readVarMap #-}
readVarMap :: VUM.Unbox a => VarMap s a -> Var -> ST s a
readVarMap (VarMap vec) (Var v) = VUM.read vec v

{-# INLINE writeVarMap #-}
writeVarMap :: VUM.Unbox a => VarMap s a -> Var -> a -> ST s ()
writeVarMap (VarMap vec) (Var v) = VUM.write vec v

{-# INLINE modifyVarMap #-}
modifyVarMap :: VUM.Unbox a => VarMap s a -> (a -> a) -> Var -> ST s ()
modifyVarMap (VarMap vec) f (Var v) = VUM.modify vec f v

{-# INLINE allVars #-}
allVars :: Int -> [Var]
allVars nVars = map Var [1..nVars]

{-# INLINE ifoldVarsM' #-}
ifoldVarsM' :: VUM.Unbox a => (b -> Var -> a -> ST s b) -> b -> VarMap s a -> ST s b
ifoldVarsM' f b (VarMap vec) = VUM.ifoldM' (\acc i x -> f acc (Var (i + 1)) x) b (VUM.drop 1 vec)

varMapToList :: VUM.Unbox a => VarMap s a -> ST s [a]
varMapToList (VarMap vec) = VUM.foldr (:) [] vec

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
foldLitsM' :: (Monad m, VUM.Unbox a) => (a -> b -> m a) -> a -> LitMap b -> m a
foldLitsM' f b (LitMap vec) = V.foldM' f b vec

{-# INLINE forLitsM_ #-}
forLitsM_ :: (Monad m) => LitMap a -> (a -> m b) -> m ()
forLitsM_ (LitMap vec) = V.forM_ vec

litMapToList :: LitMap a -> [a]
litMapToList (LitMap vec) = V.toList vec
