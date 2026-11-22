module CdclSpec where

import Test.Hspec
import Test.QuickCheck
import Control.Monad
import Data.Maybe
import qualified Data.IntSet as IS
import Data.List
import qualified Test.Inspection as TI
import qualified Data.Set as S

import qualified Cdcl
import qualified Dpll
import Rup
import Lits (toDimacs, fromDimacs)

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
    Cdcl.cdcl 0 [] `shouldBe` Dpll.dpll 0 []
    Cdcl.cdcl 0 [[]] `shouldBe` Dpll.dpll 0 [[]]
    Cdcl.cdcl 1 [[1]] `shouldBe` Dpll.dpll 1 [[1]]

  it "worked example" $ do
    let cnf = [[-10,11], [-1,-11,12], [-11,13], [-12,-13], [10,11]]
    let cdcl = Cdcl.cdcl 13 cnf
        dpll = Dpll.dpll 13 cnf
    fmap sort cdcl `shouldBe` fmap sort dpll

  it "arbitrary 3sat" $ checkCoverage $ forAll arbitraryThreeSat $
    \(nVars, cnf) -> do
      let dpll = Dpll.dpll nVars cnf
      let cdcl = Cdcl.cdcl nVars cnf

      cover 10 (isJust dpll) "SAT" $
        cover 10 (isNothing dpll) "UNSAT" $
        counterexample (show cnf) $ do
          case cdcl of
            Nothing -> dpll `shouldBe` Nothing
            Just model -> isValidModel cnf model `shouldBe` True

  it "resolution" $ do
    let
      oneLit x = (abs x, fromDimacs x)
      oneClause c = S.fromList $ map oneLit c
      resolveHelper :: Int -> [Int] -> [Int] -> [Int]
      resolveHelper on working with = map (toDimacs . snd) $ S.toDescList $ Cdcl.resolve (oneLit on) (oneClause working) (oneClause with)
    resolveHelper (-13) [-11, 13] [-12, -13] `shouldBe` [-12, -11]
    resolveHelper 12 [-11, -12] [-1, -11, 12] `shouldBe` [-11, -1]
    resolveHelper 5 [5] [-5] `shouldBe` []

  it "rup refutation" $ forAll arbitraryThreeSat $
    \(nVars, cnf) -> do
      let (rup, _) = Cdcl.cdclRup nVars cnf
      runRup cnf rup `shouldBe` Right ()
      when (isNothing $ Dpll.dpll nVars cnf) $ last rup `shouldBe` []

  it "inspection test" $ do
    case Cdcl.inspectionTestResult of
        TI.Success _   -> pure ()
        TI.Failure err -> expectationFailure (take 1000 err)
