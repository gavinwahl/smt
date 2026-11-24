module VarHeapSpec where

import Test.Hspec
import Test.QuickCheck
import Control.Monad.ST
import Control.Monad
import Data.List (nub, sortOn, sort)
import Data.Maybe
import Data.Ord

import VarHeap
import Lits

mkVar :: Int -> Var
mkVar = var . fromDimacs

smallDouble :: Gen Double
smallDouble = (/ 10.0) . fromIntegral <$> chooseInt (0, 20)

data HeapOp = Insert Var
            | Pop
            | Bumped Var Double
    deriving (Show)

genHeapOps :: Int -> Gen [HeapOp]
genHeapOps nVars = listOf $ frequency
    [
      (10, return Pop),
      (15, Insert . mkVar <$> choose (1, nVars)),
      (15, Bumped . mkVar <$> choose (1, nVars) <*> smallDouble)
    ]

makeHeap :: Int -> [Double] -> ST s (VarHeap s, VarMap s Double)
makeHeap nVars scores = do
  activity <- newVarMap nVars 0.0
  forM_ (zip (allVars nVars) scores) $ \(v,s) -> writeVarMap activity v s
  heap <- new nVars activity
  return (heap, activity)

spec :: Spec
spec = describe "VarHeap" $ do
  it "insert sift up" $ forAll (choose (1, 200)) $
    \nVars ->
      forAll (vectorOf nVars smallDouble) $
      \(scores::[Double]) ->
        forAll (resize nVars (listOf (choose (1, nVars)))) $
          \inserts -> stToIO $ do
              (heap, _) <- makeHeap nVars scores
              forM_ inserts $ \i -> do
                insert heap (mkVar i)
                heapCheck heap

  it "pop sift down" $ forAll (choose (1, 200)) $
    \nVars ->
      forAll (vectorOf nVars smallDouble) $
      \scores ->
        forAll (resize nVars (listOf (choose (1, nVars)))) $
          \inserts -> do
            let actual = runST $ do
                  (heap, activity) <- makeHeap nVars scores
                  forM_ inserts $ \i -> do
                    insert heap (mkVar i)
                    heapCheck heap

                  forM (nub inserts) $ \_ -> do
                    popped <- pop heap
                    score <- readVarMap activity (fromJust popped)
                    heapCheck heap
                    return (score, fromJust popped)

            actual `shouldBe` sortOn (Down . fst) actual
            sort (map snd actual) `shouldBe` sort (nub (map mkVar inserts))

  it "random ops" $ forAll (choose (1, 200)) $
    \nVars ->
      forAll (vectorOf nVars smallDouble) $
        \scores -> forAllShrink (genHeapOps nVars) (shrinkList shrinkNothing) $
          \ops -> runST $ do
              (heap, activity) <- makeHeap nVars scores
              forM_ ops $ \op -> do
                case op of
                  Pop -> void $ pop heap
                  Insert v -> insert heap v
                  Bumped v bump -> do
                    modifyVarMap activity (+bump) v
                    bumped heap v
                heapCheck heap
