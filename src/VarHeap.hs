{-# LANGUAGE RecordWildCards #-}
module VarHeap (
  VarHeap, new, insert, pop, bumped, inHeap, heapCheck
) where

import qualified Data.Vector.Primitive.Mutable as VPM
import Control.Monad.ST
import Data.Primitive.PrimVar
import Control.Monad

import Utils
import Lits hiding (var)


data VarHeap s = VarHeap
  { heap:: !(VPM.MVector s Var)
  , positions:: !(VarMap s Int)
  , activity:: !(VarMap s Double)
  , size:: !(PrimVar s Int)
  }

new :: Int -> VarMap s Double -> ST s (VarHeap s)
new nVars activity = do
  heap <- VPM.new nVars
  positions <- newVarMap nVars absent
  size <- newPrimVar 0
  return VarHeap { ..}

insert :: VarHeap s -> Var -> ST s ()
insert h@VarHeap {..} var = do
  alreadyIn <- inHeap h var
  unless alreadyIn $ do
    index <- readPrimVar size
    modifyPrimVar size (+1)
    siftUp h var index

pop :: VarHeap s -> ST s (Maybe Var)
pop h@VarHeap{..} = do
  sz <- readPrimVar size
  if sz == 0
     then return Nothing
     else do
       top <- VPM.read heap 0
       newTop <- keyAt h (sz - 1)
       modifyPrimVar size (subtract 1)
       siftDown h newTop 0
       writeVarMap positions top absent
       return $ Just top

bumped :: VarHeap s -> Var -> ST s ()
bumped h@VarHeap{..} var = do
  index <- readVarMap positions var
  unless (index == absent) $ siftUp h var index

inHeap :: VarHeap s -> Var -> ST s Bool
inHeap VarHeap{..} var = do
  index <- readVarMap positions var
  return $ index /= absent

data Key = Key
  { keyVar :: !Var
  , keyScore :: !Double
  }

keyAt :: VarHeap s -> Int -> ST s Key
keyAt VarHeap{..} index = do
  var <- VPM.read heap index
  score <- readVarMap activity var
  return $ Key var score

siftUp :: VarHeap s -> Var -> Int -> ST s ()
siftUp h@VarHeap{..} var start = do
    score <- readVarMap activity var
    let self = Key var score
    finalPos <- loop self start
    place h (keyVar self) finalPos
  where loop !_ 0 = return 0
        loop !self index = do
          parent <- keyAt h (parentIndex index)
          if keyScore self > keyScore parent
            then do
              place h (keyVar parent) index
              loop self (parentIndex index)
            else
              return index

siftDown :: VarHeap s -> Key -> Int -> ST s ()
siftDown h@VarHeap{..} self start = do
    sz <- readPrimVar size
    finalPos <- loop sz start
    place h (keyVar self) finalPos
  where loop sz index
          | left >= sz = return index
          | otherwise = do
              (largerIndex, largerChild) <- largerSibling h sz left
              if keyScore largerChild > keyScore self
                then do
                  place h (keyVar largerChild) index
                  loop sz largerIndex
                else
                  return index
          where left = leftChildIndex index

place :: VarHeap s -> Var -> Int -> ST s ()
place VarHeap{..} var index = do
  VPM.write heap index var
  writeVarMap positions var index

largerSibling :: VarHeap s -> Int -> Int -> ST s (Int, Key)
largerSibling h sz leftIndex = do
    left <- keyAt h leftIndex
    if rightIndex < sz then do
      right <- keyAt h rightIndex
      if keyScore right > keyScore left
         then return (rightIndex, right)
         else return (leftIndex, left)
    else return (leftIndex, left)
  where rightIndex = leftIndex + 1

getScore :: VarHeap s -> Int -> ST s Double
getScore VarHeap{..} index = do
  var <- VPM.read heap index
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
    assert "Parent score must be greater than or equal to its children" $ score <= parentScore
    p <- VPM.read heap index
    pos <- readVarMap positions p
    assert ("positions[heap[index]] == index", pos, index) $ pos == index

  forM_ (allVars $ VPM.length heap) $ \var -> do
    index <- readVarMap positions var
    when (index /= absent) $ do
      assert "Var goes off the end" $ index < sz
      heapVar <- VPM.read heap index
      assert ("heap[positions[var]] == var", heapVar, var) $ heapVar == var

absent :: Int
absent = -1
