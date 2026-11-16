module Euf where

import qualified Data.Set as Set
import qualified Data.Map as Map
import Data.List (tails, intercalate, partition)

import Smt

data Term = Constant String | Apply String [Term]
  deriving (Show, Eq, Ord)

data Atom = Equal Term Term
  deriving (Show, Eq, Ord)

showTerm :: Term -> String
showTerm (Constant c) = c
showTerm (Apply f args) = f ++ "(" ++ intercalate ", " (map showTerm args) ++ ")"

instance ShowVariable Atom where
  showVariable (Equal a b) = "(" ++ showTerm a ++ " == " ++ showTerm b ++ ")"

subterms :: Term -> [Term]
subterms term@(Constant _) = [term]
subterms term@(Apply _ args) = term : concatMap subterms args

formulaTerms :: Formula Atom -> [Term]
formulaTerms = Set.toList . Set.fromList . concatMap (\(Equal a b) -> subterms a ++ subterms b) . formulaVariables

functionalConsistency :: [Term] -> Formula Atom
functionalConsistency terms = allTrue $ map doGroup $ Map.assocs groups
  where groups = Map.fromListWith (++) [((f, length args), [args]) | Apply f args <- terms]
        doGroup ((f, _), args) = allTrue $ map (uncurry $ congruence f) $ allPairs args

congruence :: String -> [Term] -> [Term] -> Formula Atom
congruence f args args' = allTrue (zipWith equal args args')
                            `implies` equal (Apply f args) (Apply f args')


transitivity :: [Term] -> Formula Atom
transitivity terms = allTrue $ concatMap doTriple triples
  where triples = [(x, y, z) | (x : rest) <- tails terms, (y : rest') <- tails rest, z <- rest']
        doTriple (x, y, z) = [
              And (x `equal` y) (y `equal` z) `implies` (x `equal` z),
              And (y `equal` x) (x `equal` z) `implies` (y `equal` z),
              And (x `equal` z) (z `equal` y) `implies` (x `equal` y)
           ]

allPairs :: [a] -> [(a, a)]
allPairs xs = [(x, y) | (x : rest) <- tails xs, y <- rest]

equal :: Term -> Term -> Formula Atom
equal a b
  | a == b = Const True  -- reflexivity
  | otherwise = Var $ equalAtom a b

equalAtom :: Term -> Term -> Atom
equalAtom a b
  | a < b = Equal a b
  | otherwise = Equal b a  -- symmetry


proveEuf :: Formula Atom -> Maybe [[Term]]
proveEuf claim = congruenceClasses <$> prove (implies (And cong (transitivity sides)) claim)
  where terms = formulaTerms claim
        cong = functionalConsistency terms
        sides = Set.toList $ Set.fromList $ concat [[left, right] | Equal left right <- formulaVariables (And cong claim)]
        congruenceClasses assignments = classes sides
          where truths = Set.fromList [atom | Literal True atom <- assignments]
                classes [] = []
                classes (t:rest) = (t : sameAsT) : classes others
                      where (sameAsT, others) = partition (\s -> Set.member (equalAtom t s) truths) rest
