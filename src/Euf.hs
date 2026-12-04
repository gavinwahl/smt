module Euf where

import qualified Data.Set as Set
import qualified Data.Map as Map
import Data.List (tails, intercalate, foldl')

import Smt
import qualified UnionFind as UF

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

-- The smart constructors are necessary to implement symmetry and reflexivity
-- of equality for eager EUF. This rewrites equalities in case they weren't used.
normalizeEquality :: Formula Atom -> Formula Atom
normalizeEquality formula = formula >>= rewriteSymmetryAndReflexivity
  where rewriteSymmetryAndReflexivity (Equal a b) = equal a b

proveEuf :: Formula Atom -> Maybe [[Term]]
proveEuf claim' = congruenceClasses <$> prove (implies (And cong (transitivity sides)) claim)
  where claim = normalizeEquality claim'
        terms = formulaTerms claim
        cong = functionalConsistency terms
        sides = Set.toList $ Set.fromList $ concat [[left, right] | Equal left right <- formulaVariables (And cong claim)]
        congruenceClasses assignments = UF.classes sides uf
          where truths = [atom | Literal True atom <- assignments]
                uf = foldl' (\acc (Equal left right) -> UF.union left right acc) UF.empty truths


proveEufLazy :: Formula Atom -> Maybe [[Term]]
proveEufLazy claim = loop []
  where predecessors = parents (formulaTerms claim)
        loop :: [Formula Atom] -> Maybe [[Term]]
        loop lemmas = do
          counterexample <- prove (allTrue lemmas `implies` claim)
          case check counterexample of
            Left newLemmas -> loop (newLemmas ++ lemmas)
            Right model -> Just model
        check counterexample
            | null found = Right $ UF.classes sides (congruenceClosure predecessors equalities)
            | otherwise = Left $ map (lemma predecessors equalities) found
          where found = inconsistencies counterexample
                equalities = [atom | Literal True atom <- counterexample]
                sides = Set.toList $ Set.fromList $ concat [[left, right] | Equal left right <- formulaVariables claim]

lemma :: Predecessors -> [Atom] -> Atom -> Formula Atom
lemma predecessors equalities entailed = allTrue (map Var minimized) `implies` Var entailed
  where minimized = minimizeEqualities predecessors equalities entailed

-- is the atom required to be true based on the congruence closure
isForced :: UF.UnionFind Term -> Atom -> Bool
isForced uf (Equal left right) = UF.equivalent left right uf

-- This is the EUF theory checker. Check if a given conjunction of atoms is
-- consistent. Return an empty list if it's consistent, or the false atoms that
-- must be true under the theory.
inconsistencies :: [Literal Atom] -> [Atom]
inconsistencies assignments = filter (isForced congruences) inequalities
  where equalities = [atom | Literal True atom <- assignments]
        inequalities = [atom | Literal False atom <- assignments]
        terms = [term | Literal _ (Equal left right) <- assignments, term <- [left, right]]
        congruences = congruenceClosure (parents terms) equalities


-- an irreducible (not necessarily minimum) set of equalities that still imply
-- the false atom needs to be true
minimizeEqualities :: Predecessors -> [Atom] -> Atom -> [Atom]
minimizeEqualities predecessors equalities atom = loop [] equalities
  where loop kept [] = kept
        loop kept (consider : rest) | isForced uf atom = loop kept rest
                                    | otherwise = loop (consider:kept) rest
          where uf = congruenceClosure predecessors (kept ++ rest)

-- https://www21.in.tum.de/teaching/sar/SS20/6.pdf
-- > Every congruence class has an associated set that contains all nodes that
-- > are predecessors to any node in the congruence class.
-- This is that map, keyed by current equivalence class representative. It
-- starts out as a purely syntactical dag on page 7, with edges going the other
-- way (the way we actually traverse). The predecessors are merged as we merge
-- congruence classes in the UnionFind.
type Predecessors = Map.Map Term [Term]
type ClosureState = (UF.UnionFind Term, Predecessors)

congruenceClosure :: Predecessors -> [Atom] -> UF.UnionFind Term
congruenceClosure predecessors equalities = fst $ foldl' merge (UF.empty, predecessors) equalities

parents :: [Term] -> Predecessors
parents terms = Map.fromListWith (++) [(arg, [term]) | term@(Apply _ args) <- allSubTerms, arg <- args]
  where allSubTerms = Set.toList $ Set.fromList $ concatMap subterms terms

congruent :: UF.UnionFind Term -> Term -> Term -> Bool
congruent uf (Apply fName fArgs) (Apply gName gArgs)
    | fName /= gName || length fArgs /= length gArgs = False
    | otherwise = all (\(i,j) -> UF.equivalent i j uf) (zip fArgs gArgs)
congruent _ (Constant a) (Constant b) = a == b
congruent _ _ _ = False

merge :: ClosureState -> Atom -> ClosureState
merge state@(uf, predecessors) (Equal u v)
    | UF.equivalent u v uf = state
    | otherwise = foldl' mergeIfCongruent (uf', predecessors') [(u', v') | u' <- pu, v' <- pv]
  where pu = Map.findWithDefault [] (UF.find u uf) predecessors
        pv = Map.findWithDefault [] (UF.find v uf) predecessors
        uf' = UF.union u v uf
        predecessors' = Map.insert (UF.find u uf') (pu ++ pv) predecessors
        mergeIfCongruent merged@(current, _) (u', v')
            | congruent current u' v' = merge merged (Equal u' v')
            | otherwise = merged
