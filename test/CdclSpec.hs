module CdclSpec where

import Test.Hspec
import Test.QuickCheck
import Control.Monad
import Data.Maybe
import qualified Data.IntSet as IS
import qualified Test.Inspection as TI

import qualified Cdcl
import qualified Dpll
import Rup

arbitraryLiteral :: Int -> Gen Int
arbitraryLiteral nVars = oneof [choose (-nVars, -1), choose (1, nVars)]

arbitraryThreeSat :: Gen (Int, [[Int]])
arbitraryThreeSat = do
  nVars <- choose (10, 100)
  nClauses <- choose (round $ fromIntegral nVars * (3.2::Double), nVars * 5)
  clauses <- replicateM nClauses $ replicateM 3 $ arbitraryLiteral nVars
  nUnitClauses <- choose (0, 4)
  unitClauses <- replicateM nUnitClauses (replicateM 1 $ arbitraryLiteral nVars)
  return (nVars, clauses ++ unitClauses)


isValidModel :: [[Int]] -> [Int] -> Bool
isValidModel clauses model = all (any (`IS.member` trueLiterals)) clauses
  where trueLiterals = IS.fromList model

spec :: Spec
spec = describe "CDCL" $ do
  it "agrees with dpll easy" $ do
    snd (Cdcl.cdclRup 0 []) `shouldBe` Dpll.dpll 0 []
    snd (Cdcl.cdclRup 0 [[]]) `shouldBe` Dpll.dpll 0 [[]]
    snd (Cdcl.cdclRup 1 [[1]]) `shouldBe` Dpll.dpll 1 [[1]]
    snd (Cdcl.cdclRup 1 [[1, 1],[-1]]) `shouldBe` Dpll.dpll 1 [[1, 1], [-1]]

  it "worked example" $ do
    let cnf = [[-10,11], [-1,-11,12], [-11,13], [-12,-13], [10,11]]
    isValidModel cnf (fromJust $ snd $ Cdcl.cdclRup 13 cnf) `shouldBe` True

  it "arbitrary 3sat" $ checkCoverage $ forAll arbitraryThreeSat $
    \(nVars, cnf) -> do
      let (rup, result) = Cdcl.cdclRup nVars cnf

      cover 10 (isJust result) "SAT" $
        cover 10 (isNothing result) "UNSAT" $
        counterexample (show cnf) $ do
          runRup cnf rup `shouldBe` Right ()
          case result of
            Nothing -> last rup `shouldBe` []
            Just model -> isValidModel cnf model `shouldBe` True

  it "cdcl and cdclRup agree" $ forAll arbitraryThreeSat $
    \(nVars, cnf) -> do
      let (_, rupResult) = Cdcl.cdclRup nVars cnf
          plainResult = Cdcl.cdcl nVars cnf
      case plainResult of
        Nothing -> rupResult `shouldBe` Nothing
        Just model -> isValidModel cnf model `shouldBe` True

  it "inspection test" $ do
    forM_ Cdcl.inspectionTestResult $ \result ->
      case result of
        TI.Success _   -> pure ()
        TI.Failure err -> expectationFailure (take 1000 err)
