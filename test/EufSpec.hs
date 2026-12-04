{-# LANGUAGE StandaloneDeriving #-}
{-# OPTIONS_GHC -fno-warn-orphans -Wno-name-shadowing #-}
module EufSpec where


import Test.Hspec
import Test.QuickCheck hiding (subterms)
import Data.List
import Data.Maybe
import GHC.Generics (Generic)
import qualified Data.Map as Map

import Euf
import Smt (implies, iff, Formula(..), Literal(..), Env, eval, solve, allTrue, formulaVariables)
import qualified UnionFind as UF


classesToEnv :: [[Term]] -> Env Atom
classesToEnv classes (Equal a b) = any (\cls -> a `elem` cls && b `elem` cls) classes

variablePool :: Gen String
variablePool = elements ["a", "b", "c"]

functionPool :: Gen (String, Int)
functionPool = elements [("f", 0), ("g", 1), ("h", 1), ("h", 2)]

instance Arbitrary Term where
  arbitrary = sized genTerm
    where genTerm 0 = Constant <$> variablePool
          genTerm n = oneof [Constant <$> variablePool,
                             uncurry Apply <$> do
                               (f, arity) <- functionPool
                               args <- vectorOf arity (genTerm (n `div` 2))
                               return (f, args)
                            ]
  -- preserve arity
  shrink (Apply f args) = args ++ map (Apply f) (shrinkOneElement args)
  shrink _ = []

shrinkOneElement :: Arbitrary a => [a] -> [[a]]
shrinkOneElement []     = []
shrinkOneElement (x:xs) =
  [ x' : xs | x' <- shrink x ] ++
  [ x : xs' | xs' <- shrinkOneElement xs ]

instance Arbitrary Atom where
  arbitrary = Equal <$> arbitrary <*> arbitrary
  shrink = genericShrink

instance Arbitrary (Literal Atom) where
  arbitrary = Literal <$> arbitrary <*> arbitrary
  shrink = genericShrink

instance Arbitrary (Formula Atom) where
  arbitrary = sized genFormula
    where genFormula 0 = oneof [Var <$> arbitrary, Const <$> arbitrary]
          genFormula n = oneof [Var <$> arbitrary,
                                 Const <$> arbitrary,
                                 Not <$> genFormula (n `div` 2),
                                 And <$> genFormula (n `div` 2) <*> genFormula (n `div` 2),
                                 Or <$> genFormula (n `div` 2) <*> genFormula (n `div` 2),
                                 Xor <$> genFormula (n `div` 2) <*> genFormula (n `div` 2),
                                 Maj <$> genFormula (n `div` 3) <*> genFormula (n `div` 3) <*> genFormula (n `div` 3)
                               ]
  shrink = genericShrink

deriving instance Generic (Formula Atom)
deriving instance Generic (Literal Atom)
deriving instance Generic Atom

challengingLiterals :: Gen [Literal Atom]
challengingLiterals = do
  terms <- vectorOf 100 arbitrary
  atoms <- vectorOf 100 (Equal <$> elements (concatMap subterms terms) <*> elements (concatMap subterms terms))
  trueLiterals <- listOf (Literal True <$> elements atoms)
  falseAtom <- Equal <$> elements terms <*> elements terms
  let falseLiteral = Literal False falseAtom
  return (falseLiteral:trueLiterals)

-- Atoms over independent random terms rarely share a term, and a formula of
-- such atoms is decided without congruence.
termPool :: Gen [Term]
termPool = do
  let constants = map Constant ["a", "b", "c"]
  inner <- vectorOf 3 (application constants)
  outer <- vectorOf 2 (application (constants ++ inner))
  return (nub (constants ++ inner ++ outer))
  where application arguments = do
          (f, arity) <- functionPool
          Apply f <$> vectorOf arity (elements arguments)

atomOver :: [Term] -> Gen (Formula Atom)
atomOver pool = Var <$> (Equal <$> elements pool <*> elements pool)

implicationOver :: [Term] -> Gen (Formula Atom)
implicationOver pool = implies <$> (allTrue <$> listOf1 (atomOver pool)) <*> atomOver pool

formulaOver :: [Term] -> Int -> Gen (Formula Atom)
formulaOver pool 0 = atomOver pool
formulaOver pool n = oneof [atomOver pool, Not <$> half, And <$> half <*> half, Or <$> half <*> half]
  where half = formulaOver pool (n `div` 2)

formulaWithSharedTerms :: Gen (Formula Atom)
formulaWithSharedTerms = do
  pool <- termPool
  oneof [implicationOver pool, sized (formulaOver pool)]

a, b, c, d :: Term
a = Constant "a"
b = Constant "b"
c = Constant "c"
d = Constant "d"

spec :: Spec
spec = describe "EUF" $ do
    it "subterms" $ do
      let term = Apply "f" [Apply "f" [a]]
      sort (subterms term) `shouldBe` sort [a, Apply "f" [a], term]
    describe "formulaTerms" $ do
      it "simple" $ do
        let formula = And (equal a b) (equal b c)
        formulaTerms formula `shouldBe` sort [a, b, c]
      it "nested" $ do
        let formula = Not (equal (Apply "f" [Apply "g" [a]]) a)
        formulaTerms formula `shouldBe` sort [a, Apply "g" [a], Apply "f" [Apply "g" [a]]]

    describe "functionalConsistency" $ do
      it "functionalConsistency" $ do
        let terms = [a, b, Apply "f" [a], Apply "f" [b]]
        let formulaExpected = equal a b `implies` equal (Apply "f" [a]) (Apply "f" [b])
        solve (Not (functionalConsistency terms `iff` formulaExpected)) `shouldBe` Nothing

      it "3 terms" $ do
        let terms = [a, b, c, Apply "f" [a], Apply "f" [b], Apply "f" [c]]
        let formulaExpected =
              allTrue
                [
                  equal a b `implies` equal (Apply "f" [a]) (Apply "f" [b]),
                  equal a c `implies` equal (Apply "f" [a]) (Apply "f" [c]),
                  equal b c `implies` equal (Apply "f" [b]) (Apply "f" [c])
                ]
        solve (Not (functionalConsistency terms `iff` formulaExpected)) `shouldBe` Nothing

      it "arity" $ do
        let terms = [a, b, Apply "f" [a], Apply "f" [b, b]]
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
        let f_1 = Apply "f" [a]
            f_3 = Apply "f" [Apply "f" [f_1]]
            f_5 = Apply "f" [Apply "f" [f_3]]
            claim = ((f_5 `equal` a) `And` (f_3 `equal` a)) `implies` (f_1 `equal` a)
        proveEuf claim `shouldBe` Nothing
      it "false" $ do
        let claim = equal (Apply "f" [a]) (Apply "f" [b]) `implies` equal a b
        case proveEuf claim of
          Nothing -> expectationFailure "Proved a false claim"
          Just classes -> eval claim (classesToEnv classes) `shouldBe` False

      it "transitive" $ do
        let claim = (equal a b `And` equal b c `And` equal c d) `implies` equal a d
        proveEuf claim `shouldBe` Nothing

    describe "Lazy" $ do
      it "inconsistencies" $ withMaxSize 10 $ forAll challengingLiterals $ \literals -> do
          let falsehoods = inconsistencies literals
              consistent = null falsehoods
              literalToFormula (Literal True (Equal left right)) = equal left right
              literalToFormula (Literal False (Equal left right)) = Not (equal left right)
              proof = proveEuf (Not (allTrue $ map literalToFormula literals))
          counterexample (show (literals, falsehoods, proof)) $
            consistent `shouldBe` isJust proof

      it "inconsistencies paper examples" $ do
        -- example 3.2
        let f x y = Apply "f" [x, y]
            atom1 = f a b `Equal` a
            atom2 = f (f a b) b `Equal` a
        inconsistencies [Literal True atom1, Literal False atom2] `shouldBe` [atom2]
        -- example 3.3
        let f x = Apply "f" [x]
            g x y = Apply "g" [x, y]
            atom1 = a `Equal` b
            atom2 = b `Equal` c
            atom3 = g (f a) b `Equal` g (f c) a
            atom4 = f a `Equal` b
        inconsistencies [Literal True atom1, Literal True atom2, Literal True atom3, Literal False atom4] `shouldBe` []
        -- similar inconsistencies requiring true congruence closure
        let f x = Apply "f" [x]
            g x y = Apply "g" [x, y]
            atom1 = a `Equal` b
            atom2 = b `Equal` c
            atom3 = f a `Equal` f c
            atom4 = g (f a) b `Equal` g (f c) a
        inconsistencies [Literal True atom1, Literal True atom2, Literal False atom3] `shouldBe` [atom3]
        inconsistencies [Literal True atom1, Literal True atom2, Literal False atom4] `shouldBe` [atom4]

        -- one argument joined and the other not
        let g x y = Apply "g" [x, y]
            atom1 = a `Equal` b
            atom2 = g a c `Equal` g b d
        inconsistencies [Literal True atom1, Literal False atom2] `shouldBe` []

      it "minimizeEqualities" $ do
        minimizeEqualities Map.empty [Equal a c, Equal c b, Equal a b] (Equal a b) `shouldBe` [Equal a b]

      it "puzzle" $ do
        let f_1 = Apply "f" [a]
            f_3 = Apply "f" [Apply "f" [f_1]]
            f_5 = Apply "f" [Apply "f" [f_3]]
            claim = ((f_5 `equal` a) `And` (f_3 `equal` a)) `implies` (f_1 `equal` a)
        proveEufLazy claim `shouldBe` Nothing

      it "big puzzle" $ do
        -- too big to solve with eager
        -- this doesn't actually need SAT. It's a conjunction of atoms that the
        -- theory solver alone can handle.
        let f x = Apply "f" [x]
            f_1 = f a
            f_60 = iterate f a !! 60
            f_23 = iterate f a !! 23
            claim = ((f_60 `equal` a) `And` (f_23 `equal` a)) `implies` (f_1 `equal` a)
        proveEufLazy claim `shouldBe` Nothing

      it "false" $ do
        let claim = equal (Apply "f" [a]) (Apply "f" [b]) `implies` equal a b
        case proveEufLazy claim of
          Nothing -> expectationFailure "Proved a false claim"
          Just classes -> eval claim (classesToEnv classes) `shouldBe` False

      it "transitive" $ do
        let claim = (equal a b `And` equal b c `And` equal c d) `implies` equal a d
        proveEufLazy claim `shouldBe` Nothing

      it "agrees with eager" $ withNumTests 1000 $ forAllShrink formulaWithSharedTerms shrink $ \formula ->
        case (proveEuf formula, proveEufLazy formula) of
          (Nothing, lazy) -> lazy `shouldBe` Nothing
          (Just _, Nothing) -> expectationFailure "Proved a claim that has a counterexample"
          (Just _, Just classes) -> do
            let env = classesToEnv classes
                assigned atom = if env atom then Var atom else Not (Var atom)
            eval formula env `shouldBe` False
            -- Classes can falsify the claim and still not be closed under congruence.
            proveEuf (Not (allTrue (map assigned (formulaVariables formula)))) `shouldSatisfy` isJust

      it "diamond" $ do
        let y_ (i::Int) = Constant ("y_" ++ show i)
            x_ (i::Int) = Constant ("x_" ++ show i)
            z_ (i::Int) = Constant ("z_" ++ show i)
            diamond n = allTrue conditions `implies` (x_ 0 `equal` x_ n)
                where conditions = [
                                     ((y_ i `equal` x_ i) `And` (y_ i `equal` x_ (i + 1))) `Or`
                                       ((x_ i `equal` z_ i) `And` (z_ i `equal` x_ (i + 1)))
                                     | i <- [0..(n-1)]
                                   ]

        proveEufLazy (diamond 5) `shouldSatisfy` isNothing


-- union find on direct equalities only, no congruence closure, to check coverage
consistentByNaiveUnionFind :: [Literal Atom] -> Bool
consistentByNaiveUnionFind assignments = all (\(Equal left right) -> not $ UF.equivalent left right equivalenceClasses) inequalities
  where
    equivalenceClasses = foldl' (\uf (Equal left right) -> UF.union left right uf) UF.empty equalities
    equalities = [atom | Literal True atom <- assignments]
    inequalities = [atom | Literal False atom <- assignments]
