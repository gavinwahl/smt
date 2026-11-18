module Stack (newStack, push, pop, height, clear, toList, Stack) where

import Control.Monad.ST
import Data.Primitive.PrimVar

import qualified Data.Vector.Unboxed.Mutable as VUM


data Stack s a = Stack
  { items :: VUM.MVector s a
  , size :: PrimVar s Int
  }

newStack :: VUM.Unbox a => Int -> ST s (Stack s a)
newStack capacity = do
  items <- VUM.new capacity
  size <- newPrimVar 0
  return $ Stack { items, size }

{-# INLINABLE push #-}
push :: VUM.Unbox a => Stack s a -> a -> ST s ()
push stack x = do
  sz <- readPrimVar (size stack)
  VUM.write (items stack) sz x
  writePrimVar (size stack) (sz + 1)

{-# INLINABLE pop #-}
pop :: VUM.Unbox a => Stack s a -> ST s (Maybe a)
pop stack = do
  sz <- readPrimVar (size stack)
  if sz == 0
    then return Nothing
    else do
      let newSize = sz - 1
      x <- VUM.unsafeRead (items stack) newSize
      writePrimVar (size stack) newSize
      return (Just x)

{-# INLINABLE height #-}
height :: Stack s a -> ST s Int
height stack = readPrimVar (size stack)

{-# INLINABLE clear #-}
clear :: Stack s a -> ST s ()
clear stack = writePrimVar (size stack) 0

toList :: VUM.Unbox a => Stack s a -> ST s [a]
toList stack = do
  sz <- readPrimVar (size stack)
  VUM.foldr (:) [] (VUM.slice 0 sz (items stack))
