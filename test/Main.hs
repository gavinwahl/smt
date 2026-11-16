{-# OPTIONS_GHC -fno-warn-orphans #-}

module Main (main) where

import Test.Hspec
import Test.QuickCheck
import Data.Maybe
import Control.Monad
import Data.List
import Data.Bits (popCount)
import Bits

import Smt


variablePool :: Gen String
variablePool = elements ["a", "b", "c", "d"]

instance Arbitrary (Formula String) where
  arbitrary = sized genFormula
    where genFormula 0 = oneof [Var <$> variablePool, Const <$> arbitrary]
          genFormula n = oneof [Var <$> variablePool,
                                 Const <$> arbitrary,
                                 Not <$> genFormula (n `div` 2),
                                 And <$> genFormula (n `div` 2) <*> genFormula (n `div` 2),
                                 Or <$> genFormula (n `div` 2) <*> genFormula (n `div` 2)]

instance Arbitrary (Literal String) where
  arbitrary = Literal <$> arbitrary <*> variablePool

instance Arbitrary (Clause String) where
  arbitrary = do
    n <- choose (1, 3)
    Clause <$> vectorOf n arbitrary

instance Arbitrary (CNF String) where
  arbitrary = do
    n <- choose (1, 20)
    CNF <$> vectorOf n arbitrary


noEnv :: a -> Bool
noEnv = error "no env in this test"

hasUnitClause :: CNF v -> Bool
hasUnitClause (CNF clauses) = any isUnitClause clauses

isUnitClause :: Clause v -> Bool
isUnitClause (Clause [_]) = True
isUnitClause _ = False

main :: IO ()
main = hspec $ do
  describe "eval" $ do
    it "var" $ do
      let env x = x == "x"
      eval (Var "x") env `shouldBe` True
      eval (Var "y") env `shouldBe` False
    it "Const" $ do
      eval (Const True) noEnv `shouldBe` True
      eval (Const False) noEnv `shouldBe` False
    it "not" $ do
      eval (Not (Const True)) noEnv `shouldBe` False
    it "and" $ do
      eval (And (Const True) (Const False)) noEnv `shouldBe` False
      eval (And (Const True) (Const True)) noEnv `shouldBe` True
    it "or" $ do
      eval (Or (Const True) (Const False)) noEnv `shouldBe` True
      eval (Or (Const False) (Const False)) noEnv `shouldBe` False

  describe "formulaVariables" $ do
    it "var" $ do
      formulaVariables (Var "x") `shouldBe` ["x"]
    it "not" $ do
      formulaVariables (Not (Var "x")) `shouldBe` ["x"]
    it "unique" $ do
      formulaVariables (And (Var "x") (Var "x")) `shouldBe` ["x"]
    it "and" $ do
      formulaVariables (And (Var "x") (Var "y")) `shouldBe` ["x", "y"]
    it "or" $ do
      formulaVariables (Or (Var "x") (Var "y")) `shouldBe` ["x", "y"]
    it "const" $ do
      formulaVariables (Const True) `shouldBe` ([]::String)

  describe "allAssignments" $ do
    it "empty" $ do
      allAssignments ([]::String) `shouldBe` [[]]
    it "one" $ do
      allAssignments ["x"] `shouldBe` [[("x", True)], [("x", False)]]
    it "two" $ do
      allAssignments ["x", "y"] `shouldBe` [[("x", True), ("y", True)],
                                         [("x", True), ("y", False)],
                                         [("x", False), ("y", True)],
                                         [("x", False), ("y", False)]]
  describe "solve" $ do
    it "unsatisfiable" $ do
      solve (Const False :: Formula String) `shouldBe` Nothing
      solve (And (Var "x") (Not (Var "x"))) `shouldBe` Nothing
    it "oneVar" $ do
      solve (Var "x") `shouldBe` Just [("x", True)]
      solve (Not (Var "x")) `shouldBe` Just [("x", False)]
    it "soundness" $ property $
      \(f :: Formula String) -> case solve f of
        Nothing -> label "unsatisfiable" True
        Just assignment -> label "satisfiable" $ eval f (assignmentToEnv assignment)
    it "metamorphic OR" $ property $
      \(f::Formula String) g -> case solve (Or f g) of
        Nothing -> isNothing (solve f) && isNothing (solve g)
        Just _ -> True
    it "metamorphic AND" $ property $
      \(f::Formula String) g -> case solve f of
        Nothing -> isNothing (solve (And f g))
        Just _ -> True

  describe "CNF conversion" $ do
    it "no clauses" $ do
      let cnf = CNF []
      eval (cnfToFormula cnf) noEnv `shouldBe` True
    it "no literals" $ do
      let cnf = CNF [Clause []]
      eval (cnfToFormula cnf) noEnv `shouldBe` False
    it "variable equivalence" $ property $
      \(cnf::CNF String) -> (nub $ cnfVariables cnf) `shouldBe` formulaVariables (cnfToFormula cnf)
    it "eval equivalence" $ property $
      \cnf ((Fun _ env) :: Fun String Bool) ->
          eval (cnfToFormula cnf) env `shouldBe` cnfEval cnf env

  describe "literalAssign" $ do
    it "remove clause" $ do
      literalAssign (Literal True "x") (CNF [Clause [Literal True "x"], Clause [Literal True "y"]])
        `shouldBe` CNF [Clause [Literal True "y"]]
    it "remove negations" $ do
      literalAssign (Literal True "x") (CNF [Clause [Literal False "x", Literal False "y"]])
        `shouldBe` CNF [Clause [Literal False "y"]]
    it "acts like true" $ property $
      \cnf literal@(Literal polarity var) ((Fun _ env) :: Fun String Bool) ->
        cnfEval cnf (\x -> if x == var then polarity else env x)
          `shouldBe` cnfEval (literalAssign literal cnf) env

  describe "DPLL" $ do
    it "empty CNF" $ do
      dpll (CNF [] :: CNF String) `shouldBe` Just []
    it "empty clause" $ do
      dpll (CNF [Clause []] :: CNF String) `shouldBe` Nothing

    it "simple satisfiable" $ do
      fmap sort (dpll (CNF [Clause [Literal True "x"], Clause [Literal False "y"]]))
        `shouldBe` Just (sort [Literal True "x", Literal False "y"])

    it "soundness" $ property $
      \(cnf :: CNF String) -> case dpll cnf of
        Nothing -> label "unsatisfiable" True
        Just assignment -> label "satisfiable" $ cnfEval cnf (dpllAssignmentToEnv assignment)

    it "agrees with solve" $ property $
      \(cnf :: CNF String) -> case dpll cnf of
        Nothing -> solve (cnfToFormula cnf) `shouldBe` Nothing
        Just _ -> solve (cnfToFormula cnf) `shouldSatisfy` isJust

  describe "unit propagation" $ do
    it "one" $ do
      unitPropagation (CNF [Clause [Literal True "x"]]) `shouldBe` ([Literal True "x"], CNF [])

    it "two" $ do
      unitPropagation (CNF [Clause [Literal True "x"], Clause [Literal False "x", Literal False "y"]]) `shouldBe` ([Literal True "x", Literal False "y"], CNF [])

    it "conflict" $ do
      let (_, cnf') = unitPropagation (CNF [Clause [Literal True "x"], Clause [Literal False "x"]])
      cnf' `shouldBe`  CNF [Clause []]

    it "preserves true" $ property $
      \(cnf :: CNF String) (Fun _ env) -> let (assignment, cnf') = unitPropagation cnf
                                              env' var = maybe (env var) (\(Literal p _) -> p) (find (\(Literal _ v) -> v == var) assignment)
              in counterexample (show assignment) $ cnfEval cnf' env `shouldBe` cnfEval cnf env'

    it "doesn't give up" $ property $
      \(cnf :: CNF String) -> snd (unitPropagation cnf) `shouldNotSatisfy` hasUnitClause

    it "forces" $ property $ \(cnf :: CNF String) ->
      let satisfyingAssignments = solutions (cnfToFormula cnf)
          forcedAssignments = fst $ unitPropagation cnf
       in forcedAssignments `shouldSatisfy` all (\(Literal p v) -> all (\assignment -> lookup v assignment == Just p) satisfyingAssignments)

  describe "tseitin transformation" $ do
    it "agrees with solve" $ property $
      \(f :: Formula String) ->
        let cnf = tseitin f
        in case dpll cnf of
            Nothing -> counterexample (show cnf) $ solve f `shouldBe` Nothing
            Just assignments -> counterexample (show assignments) $ solve f `shouldSatisfy` isJust
    it "projects back" $ property $
      \(f :: Formula String) ->
        let assignments = dpll $ tseitin f
        in case assignments of
            Nothing -> True
            Just assignment -> let env = dpllAssignmentToEnv assignment . Left
                               in eval f env
  describe "bits" $ do
    it "iff" $ do
      eval (iff (Const True) (Const True)) noEnv `shouldBe` True
      eval (iff (Const False) (Const True)) noEnv `shouldBe` False
      eval (iff (Const True) (Const False)) noEnv `shouldBe` False
      eval (iff (Const False) (Const False)) noEnv `shouldBe` True

    it "xor" $ do
      eval (xor (Const True) (Const True)) noEnv `shouldBe` False
      eval (xor (Const False) (Const True)) noEnv `shouldBe` True
      eval (xor (Const True) (Const False)) noEnv `shouldBe` True
      eval (xor (Const False) (Const False)) noEnv `shouldBe` False

    describe "fullAdder" $ do
      let cases = [(a, b, cin) | a <- [False, True], b <- [False, True], cin <- [False, True]]
      forM_ cases $ \c -> it (show c) $ do
        let (a, b, cin) = c
        let (out, cout) = fullAdder (Const a) (Const b) (Const cin::Formula String)
        let evalOut f = fromEnum $ eval f (noEnv :: Env String)
        fromEnum a + fromEnum b + fromEnum cin
            `shouldBe` evalOut out + 2 * evalOut cout

    describe "add" $ do
        let bits = 4::Int
        let cases = [(a, b) | a <- [0..2^bits - 1], b <- [0..2^bits - 1]]
        forM_ cases $ \c -> it (show c) $ do
          let (a, b) = c
          let s = add (constantWord bits a::[Formula String]) (constantWord bits b::[Formula String])
          (a + b) `mod` (2^bits) `shouldBe` wordToInt noEnv s

    describe "wordExactlyOne" $ do
      it "is true for powers of two" $ do
        let bits = 4::Int
        forM_ [0..2^bits-1] $ \n -> do
          let word = constantWord bits n :: [Formula String]
          eval (wordExactlyOne word) noEnv `shouldBe` popCount n == 1

    it "addition is commutative" $ do
      let bits = 5::Int
      let x = symbolicWord bits "x"
      let y = symbolicWord bits "y"
      let claim = wordsEqual (add x y) (add y x)
      case prove claim of
        Nothing -> return ()
        Just env -> let xVal = wordToInt env x
                        yVal = wordToInt env y
                      in
                        expectationFailure  $ "Addition is not commutative: " ++ show xVal ++ " + " ++ show yVal

    it "power of two" $ do
      let bits = 4::Int
      let x = symbolicWord bits "x"
      let lhs = (x `wordAnd` (x `add` constantWord bits (-1))) `wordsEqual` constantWord bits 0
      let lhs' = And lhs (Not (x `wordsEqual` constantWord bits 0))
      let rhs = wordExactlyOne x
      let claim = lhs' `iff` rhs
      case prove claim of
        Nothing -> return ()
        Just env -> let xVal = wordToInt env x
                      in expectationFailure  $ "counterexample: " ++ show xVal

  describe "Dimacs" $ do
    it "encode and decode are inverses" $ property $
      \(cnf :: CNF String) -> do
        let (ints, intToV) = encodeDimacs cnf
        let cnf' = decodeDimacs intToV ints
        cnf' `shouldBe` cnf

    it "numbers variables densely" $ property $
      \(cnf :: CNF String) -> do
        let (ints, _) = encodeDimacs cnf
        maximum (concatMap (map abs) ints) `shouldBe` length (nub $ cnfVariables cnf)
