{-# OPTIONS_GHC -fno-warn-orphans #-}

module Main (main) where

import Smt
import Test.Hspec
import Test.QuickCheck
import Data.Maybe
import Data.List


variablePool :: Gen String
variablePool = elements ["a", "b", "c", "d"]

instance Arbitrary Formula where
  arbitrary = sized genFormula
    where genFormula 0 = oneof [Var <$> variablePool, Const <$> arbitrary]
          genFormula n = oneof [Var <$> variablePool,
                                 Const <$> arbitrary,
                                 Not <$> genFormula (n `div` 2),
                                 And <$> genFormula (n `div` 2) <*> genFormula (n `div` 2),
                                 Or <$> genFormula (n `div` 2) <*> genFormula (n `div` 2)]

instance Arbitrary Literal where
  arbitrary = Literal <$> arbitrary <*> variablePool

instance Arbitrary Clause where
  arbitrary = do
    n <- choose (1, 3)
    Clause <$> vectorOf n arbitrary

instance Arbitrary CNF where
  arbitrary = do
    n <- choose (1, 20)
    CNF <$> vectorOf n arbitrary


noEnv :: a -> Bool
noEnv = error "no env in this test"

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

  describe "variables" $ do
    it "var" $ do
      variables (Var "x") `shouldBe` ["x"]
    it "not" $ do
      variables (Not (Var "x")) `shouldBe` ["x"]
    it "unique" $ do
      variables (And (Var "x") (Var "x")) `shouldBe` ["x"]
    it "and" $ do
      variables (And (Var "x") (Var "y")) `shouldBe` ["x", "y"]
    it "or" $ do
      variables (Or (Var "x") (Var "y")) `shouldBe` ["x", "y"]
    it "const" $ do
      variables (Const True) `shouldBe` []

  describe "assignments" $ do
    it "empty" $ do
      assignments [] `shouldBe` [[]]
    it "one" $ do
      assignments ["x"] `shouldBe` [[("x", True)], [("x", False)]]
    it "two" $ do
      assignments ["x", "y"] `shouldBe` [[("x", True), ("y", True)],
                                         [("x", True), ("y", False)],
                                         [("x", False), ("y", True)],
                                         [("x", False), ("y", False)]]
  describe "solve" $ do
    it "unsatisfiable" $ do
      solve (Const False) `shouldBe` Nothing
      solve (And (Var "x") (Not (Var "x"))) `shouldBe` Nothing
    it "oneVar" $ do
      solve (Var "x") `shouldBe` Just [("x", True)]
      solve (Not (Var "x")) `shouldBe` Just [("x", False)]
    it "soundness" $ property $
      \f -> case solve f of
        Nothing -> label "unsatisfiable" True
        Just assignment -> label "satisfiable" $ eval f (assignmentToEnv assignment)
    it "metamorphic OR" $ property $
      \f g -> case solve (Or f g) of
        Nothing -> isNothing (solve f) && isNothing (solve g)
        Just _ -> True
    it "metamorphic AND" $ property $
      \f g -> case solve f of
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
      \cnf -> cnfVariables cnf `shouldBe` variables (cnfToFormula cnf)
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
      dpll (CNF []) `shouldBe` Just []
    it "empty clause" $ do
      dpll (CNF [Clause []]) `shouldBe` Nothing

    it "simple satisfiable" $ do
      dpll (CNF [Clause [Literal True "x"], Clause [Literal False "y"]])
        `shouldBe` Just [Literal True "x", Literal False "y"]

    it "soundness" $ property $
      \cnf -> case dpll cnf of
        Nothing -> label "unsatisfiable" True
        Just assignment -> label "satisfiable" $ cnfEval cnf (dpllAssignmentToEnv assignment)

    it "agrees with solve" $ property $
      \cnf -> case dpll cnf of
        Nothing -> solve (cnfToFormula cnf) `shouldBe` Nothing
        Just _ -> solve (cnfToFormula cnf) `shouldSatisfy` isJust

  describe "unit propagation" $ do
    it "one" $ do
      unitPropagation (CNF [Clause [Literal True "x"]]) `shouldBe` ([Literal True "x"], CNF [])

    it "two" $ do
      unitPropagation (CNF [Clause [Literal True "x"], Clause [Literal False "x", Literal False "y"]]) `shouldBe` ([Literal True "x", Literal False "y"], CNF [])

    it "conflict" $ do
      unitPropagation (CNF [Clause [Literal True "x"], Clause [Literal False "x"]]) `shouldBe` ([Literal True "x"], CNF [Clause []])

    it "preserves true" $ property $
      \cnf (Fun _ env) -> let (assignment, cnf') = unitPropagation cnf
                              env' var = maybe (env var) (\(Literal p _) -> p) (find (\(Literal _ v) -> v == var) assignment)
              in counterexample (show assignment) $ cnfEval cnf' env `shouldBe` cnfEval cnf env'

    it "doesn't give up" $ property $
      \cnf -> snd (unitPropagation cnf) `shouldNotSatisfy` hasUnitClause

    it "forces" $ property $
      \cnf -> let satisfyingAssignments = filter (cnfEval cnf . assignmentToEnv) (assignments (cnfVariables cnf))
                  forcedAssignments = fst $ unitPropagation cnf
               in forcedAssignments `shouldSatisfy` all (\(Literal p v) -> all (\assignment -> lookup v assignment == Just p) satisfyingAssignments)
