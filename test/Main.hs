{-# OPTIONS_GHC -fno-warn-orphans -Wno-name-shadowing #-}

module Main (main) where

import Test.Hspec
import Test.QuickCheck hiding (subterms)
import Data.Maybe
import Control.Monad
import Data.List
import Data.Bits (popCount, testBit)
import Bits

import Smt
import Euf
import qualified Circuit as C
import qualified Rup
import Circuit ((.+), (.==))

import qualified CdclSpec
import qualified GrowVecSpec
import qualified VarHeapSpec
import qualified ClauseDBSpec


variablePool :: Gen String
variablePool = elements ["a", "b", "c", "d"]

instance Arbitrary (Formula String) where
  arbitrary = sized genFormula
    where genFormula 0 = oneof [Var <$> variablePool, Const <$> arbitrary]
          genFormula n = oneof [Var <$> variablePool,
                                 Const <$> arbitrary,
                                 Not <$> genFormula (n `div` 2),
                                 And <$> genFormula (n `div` 2) <*> genFormula (n `div` 2),
                                 Or <$> genFormula (n `div` 2) <*> genFormula (n `div` 2),
                                 Xor <$> genFormula (n `div` 2) <*> genFormula (n `div` 2),
                                 Maj <$> genFormula (n `div` 3) <*> genFormula (n `div` 3) <*> genFormula (n `div` 3)
                               ]

genClausey :: Int -> Gen (Formula String)
genClausey 0 = Var <$> variablePool
genClausey n = frequency [(2, Var <$> variablePool),
                          (3, Not <$> genClausey (n `div` 2)),
                          (3, Or <$> genClausey (n `div` 2) <*> genClausey (n `div` 2)),
                          (2, And <$> genClausey (n `div` 2) <*> genClausey (n `div` 2))]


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
  describe "CDCL" CdclSpec.spec
  describe "GrowVec" GrowVecSpec.spec
  describe "VarHeap" VarHeapSpec.spec
  describe "ClauseDB" ClauseDBSpec.spec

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
      \(cnf::CNF String) -> nub (cnfVariables cnf) `shouldBe` formulaVariables (cnfToFormula cnf)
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
      unitPropagation (CNF [Clause [Literal True "x"], Clause [Literal False "x", Literal False "y"]])
          `shouldBe` ([Literal True "x", Literal False "y"], CNF [])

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

    it "convertClause fast path unit" $ do
      let (a, b, c) = (Var "a", Var "b", Var "c")
      tseitin (And a (Not a)) `shouldBe` CNF [Clause [Literal True (Left "a")], Clause [Literal False (Left "a")]]
      tseitin (Or a (Not b)) `shouldBe` CNF [Clause [Literal True (Left "a"), Literal False (Left "b")]]
      tseitin (Not (And a b)) `shouldBe` CNF [Clause [Literal False (Left "a"), Literal False (Left "b")]]
      tseitin (Not (And a (Not (Or b c)))) `shouldBe` CNF [Clause [Literal False (Left "a"), Literal True (Left "b"), Literal True (Left "c")]]
      tseitin (Not (Not a)) `shouldBe` CNF [Clause [Literal True (Left "a")]]
      convertClause (Not (And a (Or b c))) `shouldBe` Nothing

    it "convertClause fast path equivalence" $ property $ checkCoverage $ forAll (sized genClausey) $
      \(f :: Formula String) (Fun _ env) ->
        case convertClause f of
          Nothing -> discard
          Just clause ->
            label (show (length clause) ++ " literals") $
            cover 5 (length clause >= 3) "3+ literals" $
            cnfEval (CNF [Clause clause]) env `shouldBe` eval f env

    it "conjuncts unit" $ do
      let (p, c) = (Var "p", Var "c")
      conjuncts (Not (implies p c)) `shouldBe` [Not c, p]

    it "conjuncts equivalence" $ property $ checkCoverage $
      \(f :: Formula String) (Fun _ env) ->
        let theConjuncts = conjuncts f
        in
          label (show (length theConjuncts) ++ " conjuncts") $
          cover 3 (length theConjuncts >= 3) "3+ conjuncts" $
          eval (allTrue theConjuncts) env `shouldBe` eval f env

    it "conjuncts collision" $ do
      let (a, b, c, d) = (Var "a", Var "b", Var "c", Var "d")
          f = And (Not (And a b)) (Not (Not (And c d)))
      isJust (dpll (tseitin f)) `shouldBe` isJust (solve f)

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

    it "fullAdder" $ do
      let cases = [(a, b, cin) | a <- [False, True], b <- [False, True], cin <- [False, True]]
      forM_ cases $ \c -> do
          let (a, b, cin) = c
              (out, cout) = fullAdder (Const a) (Const b) (Const cin::Formula String)
              evalOut f = fromEnum $ eval f (noEnv :: Env String)
          (c, fromEnum a + fromEnum b + fromEnum cin) `shouldBe` (c, evalOut out + 2 * evalOut cout)

    let bits = 4::Int
    it "add" $ property $ forAll ((,) <$> choose (0, 2^bits - 1) <*> choose (0, 2^bits - 1)) $
      \(a, b) ->
        let s = add (constantWord bits a::[Formula String]) (constantWord bits b::[Formula String])
         in (a + b) `mod` (2^bits) `shouldBe` wordToInt noEnv s

    it "wordExactlyOne is true for powers of two" $ do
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
        Just env -> let xVal = wordToInt (dpllAssignmentToEnv env) x
                        yVal = wordToInt (dpllAssignmentToEnv env) y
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
        Just env -> let xVal = wordToInt (dpllAssignmentToEnv env) x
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


  describe "EUF" $ do
    it "subterms" $ do
      let term = Apply "f" [Apply "f" [Constant "a"]]
      sort (subterms term) `shouldBe` sort [Constant "a", Apply "f" [Constant "a"], term]
    describe "formulaTerms" $ do
      it "simple" $ do
        let formula = And (equal (Constant "a") (Constant "b")) (equal (Constant "b") (Constant "c"))
        formulaTerms formula `shouldBe` sort [Constant "a", Constant "b", Constant "c"]
      it "nested" $ do
        let formula = Not (equal (Apply "f" [Apply "g" [Constant "a"]]) (Constant "a"))
        formulaTerms formula `shouldBe` sort [Constant "a", Apply "g" [Constant "a"], Apply "f" [Apply "g" [Constant "a"]]]

    describe "functionalConsistency" $ do
      it "functionalConsistency" $ do
        let terms = [Constant "a", Constant "b", Apply "f" [Constant "a"], Apply "f" [Constant "b"]]
        let formulaExpected = equal (Constant "a") (Constant "b") `implies` equal (Apply "f" [Constant "a"]) (Apply "f" [Constant "b"])
        solve (Not (functionalConsistency terms `iff` formulaExpected)) `shouldBe` Nothing

      it "3 terms" $ do
        let terms = [Constant "a", Constant "b", Constant "c", Apply "f" [Constant "a"], Apply "f" [Constant "b"], Apply "f" [Constant "c"]]
        let formulaExpected =
              allTrue
                [
                  equal (Constant "a") (Constant "b") `implies` equal (Apply "f" [Constant "a"]) (Apply "f" [Constant "b"]),
                  equal (Constant "a") (Constant "c") `implies` equal (Apply "f" [Constant "a"]) (Apply "f" [Constant "c"]),
                  equal (Constant "b") (Constant "c") `implies` equal (Apply "f" [Constant "b"]) (Apply "f" [Constant "c"])
                ]
        solve (Not (functionalConsistency terms `iff` formulaExpected)) `shouldBe` Nothing

      it "arity" $ do
        let terms = [Constant "a", Constant "b", Apply "f" [Constant "a"], Apply "f" [Constant "b", Constant "b"]]
        solve (Not (functionalConsistency terms)) `shouldBe` Nothing

    describe "transitivity" $ do
      it "3 terms" $ do
        let (x, y, z) = (Constant "x", Constant "y", Constant "z")
        let expected = allTrue [
                (equal x y `And` equal y z) `implies` equal x z,
                (equal y z `And` equal z x) `implies` equal y x,
                (equal y x `And` equal x z) `implies` equal y z
              ]
        solve (Not (transitivity [x, y, z] `iff` expected)) `shouldBe` Nothing

    describe "proveEuf" $ do
      it "puzzle" $ do
        let a = Constant "a"
            f_1 = Apply "f" [a]
            f_3 = Apply "f" [Apply "f" [f_1]]
            f_5 = Apply "f" [Apply "f" [f_3]]
            claim = ((f_5 `equal` a) `And` (f_3 `equal` a)) `implies` (f_1 `equal` a)
        proveEuf claim `shouldBe` Nothing
      it "false" $ do
        let a = Constant "a"
            b = Constant "b"
            claim = equal (Apply "f" [a]) (Apply "f" [b]) `implies` equal a b
        case proveEuf claim of
          Nothing -> expectationFailure "Proved a false claim"
          Just classes -> eval claim (classesToEnv classes) `shouldBe` False

      it "transitive" $ do
        let a = Constant "a"
            b = Constant "b"
            c = Constant "c"
            d = Constant "d"
            claim = (equal a b `And` equal b c `And` equal c d) `implies` equal a d
        proveEuf claim `shouldBe` Nothing

    describe "builder" $ do
      let cases =
            [ (Var "x", True)
            , (Not (Var "x"), False)
            , (And (Var "x") (Var "y"), False)
            , (Or (Var "x") (Var "y"), True)
            ]
          env = assignmentToEnv [ ("x", True) , ("y", False) ]
      forM_ cases $ \(f, expected) ->
        it (show f ++ " evaluates to " ++ show expected) $ do
          C.evalBit (C.fromFormula f) env `shouldBe` expected

      it "agrees with eval" $ property $
        \(f :: Formula String) (Fun _ env) -> do
          let lit = C.fromFormula f
          C.evalBit lit env `shouldBe` eval f env

      it "agrees with solve" $ property $
        \(f :: Formula String) ->
          case C.solveCircuit (C.fromFormula f) of
            Nothing -> solve f `shouldBe` Nothing
            Just solution -> do
              solve f `shouldNotBe` Nothing
              let permissiveEnv var = fromMaybe False (lookup var solution)
              eval f permissiveEnv `shouldBe` True

      it "addition is commutative" $ do
        let bits = 8::Int
            x = C.symbolicWord bits "x"
            y = C.symbolicWord bits "y"
            claim = C.not <$> (x .+ y .== y .+ x)
        C.circuitClauses claim `shouldBe` [[1], [-1]] -- everything gets folded

      it "addition is associative" $ do
        let bits = 4::Int
            x = C.symbolicWord bits "x"
            y = C.symbolicWord bits "y"
            z = C.symbolicWord bits "z"
            claim = C.not <$> ((x .+ y) .+ z .== x .+ (y .+ z))
        case C.solveCircuit claim of
          Nothing -> return ()
          Just env -> expectationFailure  $ "Addition is not associative: " ++ show env

      let bits = 16::Int
          x = C.symbolicWord bits "x"
          y = C.symbolicWord bits "y"
          action = x .+ y
      it "adds" $ forAll ((,) <$> choose (0, 2^bits - 1) <*> choose (0, 2^bits - 1)) $
          \(a, b) ->
            let env = assignmentToEnv $
                        [("x." ++ show i, testBit a i) | i <- [0..bits - 1]] ++
                        [("y." ++ show i, testBit b i) | i <- [0..bits - 1]]
             in
                    C.evalWord action env `shouldBe` (a + b) `mod` (2^bits)

  describe "RUP" $ do
    let formula = [[1,2], [1,-2], [-1,2], [-1,-2]]
    it "empty proof" $ do
      Rup.runRup formula [] `shouldBe` Right ()
    it "unit propagation alone" $ do
      Rup.runRup [[1], [-1]] [[]] `shouldBe` Right ()
    it "valid proof" $ do
      Rup.runRup formula [[1], []] `shouldBe` Right ()
    it "tautology" $ do
      Rup.runRup [[-1, 1]] [[-1, 1]] `shouldBe` Right ()
    it "doesn't follow" $ do
      Rup.runRup [[1, 2]] [[1]] `shouldBe` Left (0, [1])
    it "wrong order" $ do
      Rup.runRup [[1, 2]] [[1, 2], [1]] `shouldBe` Left (1, [1])
    it "stops on first bad lemma" $ do
      Rup.runRup [[1, 2]] [[1], [2]] `shouldBe` Left (0, [1])
    it "claim is false" $ do
      Rup.runRup ([]:formula) [[1], []] `shouldBe` Right ()
    it "empty list" $ do
      Rup.runRup [] [] `shouldBe` Right ()
      Rup.runRup [] [[]] `shouldBe` Left (0, [])
    it "variable in proof but not claim" $ do
      Rup.runRup [[1,2]] [[3,1,2], []] `shouldBe` Left (1, [])

classesToEnv :: [[Term]] -> Env Atom
classesToEnv classes (Equal a b) = any (\cls -> a `elem` cls && b `elem` cls) classes
