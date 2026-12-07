module BVE where


import Data.Set (Set)
import qualified Data.Set as Set
import Data.Foldable
import Data.List


type Lit = Int
type RUP = [Clause]
type Clause = Set Lit
type Formula = Set Clause
type ReconstructionStack = [(Lit, Clause)]
type Queue = [Clause]

listToFormula :: [[Int]] -> Formula
listToFormula formula = Set.fromList (map Set.fromList formula)

simplify :: Formula -> (RUP, ReconstructionStack, Formula)
simplify original = loop subsumptionRup [] simplified
  where original' = Set.filter (not . tautology) original
        (subsumptionRup, simplified) = subsumeLoop [] original' (Set.toList original')
        loop rup stack formula =
          case eliminateBestVariable formula of
            Just (afterElimination, resolvents, stackEntries) ->
              let (rup', subsumed) = subsumeLoop (rup ++ resolvents) afterElimination resolvents in
                  loop rup' (stackEntries ++ stack) subsumed
            Nothing -> (rup, stack, formula)

subsumeLoop :: RUP -> Formula -> Queue -> (RUP, Formula)
subsumeLoop rup formula [] = (rup, formula)
subsumeLoop rup formula (clause:rest) =
  case foldMap' (subsumeStep clause) formula of
    (formula', newClauses) -> subsumeLoop (rup ++ newClauses) formula' (newClauses ++ rest)

subsumeStep :: Clause -> Clause -> (Formula, [Clause])
subsumeStep clause candidate =
  case subsumeOrStrengthen clause candidate of
    Nothing -> (Set.empty, [])
    Just strengthened | strengthened == candidate -> (Set.singleton candidate, [])
                      | otherwise -> (Set.singleton strengthened, [strengthened])

eliminateBestVariable :: Formula -> Maybe (Formula, [Clause], ReconstructionStack)
eliminateBestVariable formula = asum $ map (eliminateVariable formula) bestVariables
  where bestVariables = sortOn (cost formula) (Set.toList $ variables formula)

eliminateVariable :: Formula -> Int -> Maybe (Formula, [Clause], ReconstructionStack)
eliminateVariable formula var
    | boundMet = Just (Set.fromList resolvents <> formula Set.\\ positives Set.\\ negatives, resolvents, stackEntries)
    | otherwise = Nothing
  where (positives, negatives) = (occurrences formula var, occurrences formula (neg var))
        stackEntries = (neg witness, Set.singleton (neg witness)):[(witness, clause) | clause <- Set.toList stored]
        resolvents = filter (not . tautology) [resolve var i j | i <- Set.toList positives, j <- Set.toList negatives]
        bound = Set.size positives + Set.size negatives
        boundMet = null $ drop bound resolvents
        (witness, stored) | Set.size positives < Set.size negatives = (var, positives)
                          | otherwise = (neg var, negatives)


occurrences :: Formula -> Lit -> Set Clause
occurrences formula lit = Set.filter (Set.member lit) formula

countOccurrences :: Formula -> Lit -> Int
countOccurrences formula lit = Set.size $ occurrences formula lit

cost :: Formula -> Lit -> Int
cost formula lit = countOccurrences formula lit * countOccurrences formula (neg lit)

variables :: Formula -> Set Int
variables formula = Set.unions $ Set.map (Set.map abs) formula

reconstruct :: ReconstructionStack -> Set Lit -> Set Lit
reconstruct [] model = model
reconstruct ((lit, clause):rest) model | clauseSatisfied clause model = reconstruct rest model
                                       | otherwise = reconstruct rest $ Set.insert lit $ Set.delete (neg lit) model

clauseSatisfied :: Clause -> Set Lit -> Bool
clauseSatisfied clause model = not $ Set.disjoint clause model

resolve :: Lit -> Clause -> Clause -> Clause
resolve lit a b = Set.delete lit $ Set.delete (neg lit) $ a <> b

tautology :: Clause -> Bool
tautology clause = any (\lit -> Set.member (neg lit) clause) clause

subsumeOrStrengthen :: Clause -> Clause -> Maybe Clause
subsumeOrStrengthen a b | a == b = Just b
                        | [] <- difference = Nothing
                        | [l] <- difference = Just $ Set.delete (neg l) b
                        | otherwise = Just b
  where difference = Set.toList (Set.difference a b)

neg :: Lit -> Lit
neg lit = -lit
