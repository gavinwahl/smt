module Stack (newStack, push, pop, height, clear, toList, Stack) where

import Data.STRef
import Control.Monad.ST

import qualified Data.Vector.Unboxed.Mutable as VUM


data Stack s a = Stack
  { items :: VUM.MVector s a
  , size :: STRef s Int
  }

newStack :: VUM.Unbox a => Int -> ST s (Stack s a)
newStack capacity = do
  items <- VUM.new capacity
  size <- newSTRef 0
  return $ Stack { items, size }

push :: VUM.Unbox a => Stack s a -> a -> ST s ()
push stack x = do
  sz <- readSTRef (size stack)
  VUM.write (items stack) sz x
  writeSTRef (size stack) (sz + 1)

pop :: VUM.Unbox a => Stack s a -> ST s (Maybe a)
pop stack = do
  sz <- readSTRef (size stack)
  if sz == 0
    then return Nothing
    else do
      let newSize = sz - 1
      x <- VUM.read (items stack) newSize
      writeSTRef (size stack) newSize
      return (Just x)

height :: Stack s a -> ST s Int
height stack = readSTRef (size stack)

clear :: Stack s a -> ST s ()
clear stack = writeSTRef (size stack) 0

toList :: VUM.Unbox a => Stack s a -> ST s [a]
toList stack = do
  sz <- readSTRef (size stack)
  VUM.foldr (:) [] (VUM.slice 0 sz (items stack))
