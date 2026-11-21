module GrowVecSpec where

import Test.Hspec
import Test.QuickCheck
import Control.Monad

import qualified GrowVec

spec :: Spec
spec = describe "GrowVec" $ do
  it "invariant" $
    forAll (choose (0, 100)) $ \cap (ops::[Int]) -> do
      stack <- GrowVec.new cap
      forM_ ops (GrowVec.push stack)
      list <- GrowVec.toList stack
      list `shouldBe` ops
      GrowVec.height stack >>= (`shouldBe` length ops)
      unless (null ops) $
        GrowVec.read stack (length ops - 1) >>= (`shouldBe` last ops)
      mapM_ (\x -> GrowVec.pop stack >>= (`shouldBe` Just x)) (reverse ops)
      GrowVec.pop stack >>= (`shouldBe` Nothing)

  it "clear" $ do
    stack <- GrowVec.new @IO @Int 10
    GrowVec.push stack 1
    GrowVec.height stack >>= (`shouldBe` 1)
    GrowVec.clear stack
    GrowVec.height stack >>= (`shouldBe` 0)
