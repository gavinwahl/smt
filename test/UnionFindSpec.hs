module UnionFindSpec where

import Test.Hspec
import Test.QuickCheck
import Control.Monad
import qualified Data.Set as Set
import Data.List
import Data.Maybe

import qualified UnionFind as UF

elemRange :: [Int]
elemRange = [0..9]

arbitraryPairs :: Gen (Int, Int)
arbitraryPairs = (,) <$> elements elemRange <*> elements elemRange

spec :: Spec
spec = describe "UnionFind" $ do
        it "empty find" $ do
          let uf::UF.UnionFind Int = UF.empty
          UF.find 1 uf `shouldBe` 1
          UF.find 2 uf `shouldBe` 2

        it "union of two elements that have never been merged" $ do
          let uf::UF.UnionFind Int = UF.union 1 2 UF.empty
          UF.equivalent 1 2 uf `shouldBe` True
          UF.equivalent 2 1 uf `shouldBe` True
          UF.equivalent 3 1 uf `shouldBe` False
          UF.equivalent 2 3 uf `shouldBe` False

        it "union of two elements that aren't roots" $ do
          let uf::UF.UnionFind Int = UF.union 2 4 $ UF.union 3 4 $ UF.union 1 2 UF.empty
          UF.equivalent 1 2 uf `shouldBe` True
          UF.equivalent 2 3 uf `shouldBe` True
          UF.equivalent 3 4 uf `shouldBe` True

        it "Merging what's already merged" $ do
          let uf::UF.UnionFind Int = UF.union 1 1 $ UF.union 1 2 $ UF.union 1 2 UF.empty
          UF.equivalent 1 1 uf `shouldBe` True
          UF.equivalent 1 2 uf `shouldBe` True

        it "arbitrary unions" $ forAllShrink (listOf arbitraryPairs) (shrinkList shrinkNothing) $ \unions -> do
          let step (model, uf) (x, y) = do
                  let uf' = UF.union x y uf
                      xSet = findRepresentativeSet x model
                      ySet = findRepresentativeSet y model
                      model' = Set.union xSet ySet:filter (\s -> s /= xSet && s /= ySet) model
                  uf' `shouldSatisfy` UF.isWellFormed
                  checkModel model' uf'
                  return (model', uf')
              findRepresentativeSet x model = fromMaybe (Set.singleton x) (find (Set.member x) model)
              checkModel model uf = do
                sort (map Set.fromList $ UF.classes elemRange uf) `shouldBe` sort model
                forM_ [(i, j) | i <- elemRange, j <- elemRange] $ \(i, j) -> do
                  let iSet = findRepresentativeSet i model
                      jSet = findRepresentativeSet j model
                  UF.equivalent i j uf `shouldBe` iSet == jSet
          foldM_ step ([Set.singleton i | i <- elemRange], UF.empty) unions
