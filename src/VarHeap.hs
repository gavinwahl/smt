{-# LANGUAGE RecordWildCards #-}
module VarHeap (
  VarHeap, new, insert, pop, bumped, inHeap, heapCheck
) where

import qualified Data.Vector.Unboxed.Mutable as VUM
import Control.Monad.ST
import Data.Primitive.PrimVar
import Control.Monad
import GHC.Stack

import Lits hiding (var)

data VarHeap s = VarHeap
  { heap:: !(VUM.MVector s Var)
  , positions:: !(VarMap s Int)
  , activity:: !(VarMap s Double)
  , size:: !(PrimVar s Int)
  }

new :: Int -> VarMap s Double -> ST s (VarHeap s)
new nVars activity = do
  heap <- VUM.new nVars
  positions <- newVarMap nVars absent
  size <- newPrimVar 0
  return VarHeap { ..}

insert :: VarHeap s -> Var -> ST s ()
insert h@VarHeap {..} var = do
  alreadyIn <- inHeap h var
  unless alreadyIn $ do
    index <- readPrimVar size
    VUM.write heap index var
    writeVarMap positions var index
    modifyPrimVar size (+1)
    siftUp h index

pop :: VarHeap s -> ST s (Maybe Var)
pop h@VarHeap{..} = do
  sz <- readPrimVar size
  if sz == 0
     then return Nothing
     else do
       top <- VUM.read heap 0
       modifyPrimVar size (subtract 1)
       swap h 0 (sz - 1)
       siftDown h 0
       writeVarMap positions top absent
       return $ Just top

bumped :: VarHeap s -> Var -> ST s ()
bumped h@VarHeap{..} var = do
  index <- readVarMap positions var
  unless (index == absent) $ siftUp h index

inHeap :: VarHeap s -> Var -> ST s Bool
inHeap VarHeap{..} var = do
  index <- readVarMap positions var
  return $ index /= absent

siftUp :: VarHeap s -> Int -> ST s ()
siftUp _ 0 = return ()
siftUp h index = do
  score <- getScore h index
  let parent = parentIndex index
  parentScore <- getScore h parent
  when (score > parentScore) $ do
    swap h parent index
    siftUp h parent

siftDown :: VarHeap s -> Int -> ST s ()
siftDown h@VarHeap{..} start = do
    score <- getScore h start
    sz <- readPrimVar size
    loop score sz start
  where loop score sz index = do
          let left = leftChildIndex index
          when (left < sz) $ do
            (largerIndex, largerScore) <- largerSibling h sz left
            when (largerScore > score) $ do
              swap h index largerIndex
              loop score sz largerIndex

largerSibling :: VarHeap s -> Int -> Int -> ST s (Int, Double)
largerSibling h sz left = do
    leftScore <- getScore h left
    if right < sz then do
      rightScore <- getScore h right
      if rightScore > leftScore
         then return (right, rightScore)
         else return (left, leftScore)
    else return (left, leftScore)
  where right = left + 1

swap :: VarHeap s -> Int -> Int -> ST s ()
swap VarHeap {..} a b = do
  varA <- VUM.read heap a
  varB <- VUM.read heap b
  VUM.swap heap a b
  writeVarMap positions varA b
  writeVarMap positions varB a

getScore :: VarHeap s -> Int -> ST s Double
getScore VarHeap{..} index = do
  var <- VUM.read heap index
  readVarMap activity var

parentIndex :: Int -> Int
parentIndex i = (i - 1) `div` 2

leftChildIndex :: Int -> Int
leftChildIndex i = 2 * i + 1
-- rightChildIndex i = 2 * i + 2

heapCheck :: VarHeap s -> ST s ()
heapCheck h@VarHeap {..} = do
  sz <- readPrimVar size
  forM_ [1..sz-1] $ \index -> do
    score <- getScore h index
    parentScore <- getScore h (parentIndex index)
    assert (score <= parentScore) "Parent score must be greater than or equal to its children"
    p <- VUM.read heap index
    pos <- readVarMap positions p
    assert (pos == index) ("positions[heap[index]] == index", pos, index)

  forM_ (allVars $ VUM.length heap) $ \var -> do
    index <- readVarMap positions var
    when (index /= absent) $ do
      assert (index < sz) "Var goes off the end"
      heapVar <- VUM.read heap index
      assert (heapVar == var) ("heap[positions[var]] == var", heapVar, var)

absent :: Int
absent = -1

assert :: (HasCallStack, Show a, Monad m) => Bool -> a -> m ()
assert cond reason = unless cond (error $ show reason)
