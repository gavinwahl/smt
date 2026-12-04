module Smt where
import Data.List (nub, find, intercalate)
import Data.Maybe
import Control.Monad.State
import qualified Data.Map as Map
import Data.Tuple (swap)
import qualified Data.Set as Set
import Control.Monad (replicateM, ap)

import qualified Dpll
import qualified Dimacs


data Formula v = Var v
             | Not (Formula v)
             | And (Formula v) (Formula v)
             | Or (Formula v) (Formula v)
             | Const Bool
             -- not necessary, but much more efficient tseitin encoding
             | Xor (Formula v) (Formula v)
             | Maj (Formula v) (Formula v) (Formula v)
             deriving (Eq, Functor)

instance Applicative Formula where
  pure = Var
  (<*>) = ap

instance Monad Formula where
  Var x >>= f = f x
  Const b >>= _ = Const b
  Not a >>= f = Not (a >>= f)
  And a b >>= f = And (a >>= f) (b >>= f)
  Or a b >>= f = Or (a >>= f) (b >>= f)
  Xor a b >>= f = Xor (a >>= f) (b >>= f)
  Maj a b c >>= f = Maj (a >>= f) (b >>= f) (c >>= f)

-- | The name a variable is printed with.
class ShowVariable v where
  showVariable :: v -> String

instance ShowVariable String where
  showVariable = id

-- | Fresh variables print with a subscript, so they can't be mistaken for the formula's own.
instance ShowVariable v => ShowVariable (Either v Int) where
  showVariable (Left x) = showVariable x
  showVariable (Right n) = 't' : map subscript (show n)
    where subscript digit = toEnum (fromEnum '₀' + fromEnum digit - fromEnum '0')

-- | `!` binds tighter than `&&`, which binds tighter than `||`.
-- Nested `&&`s and `||`s print without parentheses because both are associative.
-- `^` is always parenthesized, because its precedence is confusing
instance ShowVariable v => Show (Formula v) where
  showsPrec _ (Var x) = showString (showVariable x)
  showsPrec _ (Const b) = showString (if b then "true" else "false")
  showsPrec d (Or a b) = showParen (d > 1) $ showsPrec 1 a . showString " || " . showsPrec 1 b
  showsPrec d (Xor a b) = showParen (d > 0) $ showsPrec 3 a . showString " ^ " . showsPrec 3 b
  showsPrec d (And a b) = showParen (d > 2) $ showsPrec 2 a . showString " && " . showsPrec 2 b
  showsPrec _ (Maj a b c) = showString $ "Maj(" ++ show a ++ ", " ++ show b ++ ", " ++ show c ++ ")"
  showsPrec _ (Not f) = showChar '!' . showsPrec 3 f

type Env v = v -> Bool

eval :: Formula v -> Env v -> Bool
eval (Var x) env = env x
eval (Not f) env = not (eval f env)
eval (And f1 f2) env = eval f1 env && eval f2 env
eval (Or f1 f2) env = eval f1 env || eval f2 env
eval (Xor f1 f2) env = eval f1 env /= eval f2 env
eval (Maj a b c) env = length (filter id [eval a env, eval b env, eval c env]) >= 2
eval (Const b) _ = b

formulaVariables :: (Eq v) => Formula v -> [v]
formulaVariables (Var x) = [x]
formulaVariables (Not f) = formulaVariables f
formulaVariables (And f1 f2) = nub $ formulaVariables f1 ++ formulaVariables f2
formulaVariables (Or f1 f2) = nub $ formulaVariables f1 ++ formulaVariables f2
formulaVariables (Xor f1 f2) = nub $ formulaVariables f1 ++ formulaVariables f2
formulaVariables (Maj f1 f2 f3) = nub $ formulaVariables f1 ++ formulaVariables f2 ++ formulaVariables f3
formulaVariables (Const _) = []

allAssignments :: [v] -> [[(v, Bool)]]
allAssignments xs = map (zip xs) bools
  where n = length xs
        bools = replicateM n [True, False]

solve :: (Eq v) => Formula v -> Maybe [(v, Bool)]
solve = listToMaybe . solutions

solutions :: (Eq v) => Formula v -> [[(v, Bool)]]
solutions f = filter (eval f . assignmentToEnv) (allAssignments (formulaVariables f))

assignmentToEnv :: (Eq v) => [(v, Bool)] -> Env v
assignmentToEnv assignment x = fromJust $ lookup x assignment

data Literal v = Literal Bool v
    deriving (Eq, Ord, Functor)

newtype Clause v = Clause [Literal v]
    deriving (Eq)

newtype CNF v = CNF [Clause v]
    deriving (Eq)

instance ShowVariable v => Show (Literal v) where
  show (Literal True x) = showVariable x
  show (Literal False x) = '!' : showVariable x

-- | Prints with the same precedence as an `Or` in a 'Formula'.
instance ShowVariable v => Show (Clause v) where
  showsPrec _ (Clause []) = showString "false"
  showsPrec d (Clause literals) =
    showParen (d > 1 && length literals > 1) $ showString (intercalate " || " (map show literals))

instance ShowVariable v => Show (CNF v) where
  show (CNF []) = "true"
  show (CNF clauses) = intercalate " && " [showsPrec 2 clause "" | clause <- clauses]

cnfToFormula :: CNF v -> Formula v
cnfToFormula (CNF clauses) = allTrue $ map clauseToFormula clauses
    where clauseToFormula (Clause literals) = anyTrue $ map literalToFormula literals
          literalToFormula (Literal True x) = Var x
          literalToFormula (Literal False x) = Not (Var x)

cnfVariables :: (Eq v) => CNF v -> [v]
cnfVariables (CNF clauses) = concatMap clauseVariables clauses
    where clauseVariables (Clause literals) = map literalVariable literals
          literalVariable (Literal _ x) = x

cnfEval :: CNF v -> Env v -> Bool
cnfEval (CNF clauses) env = all clauseEval clauses
    where clauseEval (Clause literals) = any literalEval literals
          literalEval (Literal polarity x) = env x == polarity

literalAssign :: (Eq v) => Literal v -> CNF v -> CNF v
literalAssign literal@(Literal polarity var) (CNF clauses) =
    CNF $ map removeNegation (filter (not . satisfied) clauses)
  where
    satisfied (Clause literals) = literal `elem` literals
    removeNegation (Clause literals) = Clause $ filter (/= Literal (not polarity) var) literals

dpll :: (Ord v) => CNF v -> Maybe [Literal v]
dpll formula = map (decodeDimacsLiteral intToV) <$> Dpll.dpll nVars ints
  where
    (ints, intToV) = encodeDimacs formula
    nVars = Map.size intToV

dpllAssignmentToEnv :: (Eq v) => [Literal v] -> Env v
dpllAssignmentToEnv assignment x = case find (\(Literal _ var) -> var == x) assignment of
    Just (Literal polarity _) -> polarity
    Nothing -> False -- doesn't matter, the variable is unassigned


unitPropagation :: (Ord v) => CNF v -> ([Literal v], CNF v)
unitPropagation formula = case Dimacs.unitPropagation nVars ints of
    Nothing -> ([], CNF [Clause []])
    Just (forced, simplified, _) -> (map (decodeDimacsLiteral intToV) forced, decodeDimacs intToV simplified)
  where
    (ints, intToV) = encodeDimacs formula
    nVars = Map.size intToV


freshVar :: State Int (Either v Int)
freshVar = do
    n <- get
    put (n + 1)
    return $ Right n

negateLiteral :: Literal v -> Literal v
negateLiteral (Literal polarity var) = Literal (not polarity) var

tseitinHelper :: Formula v -> State Int (Literal (Either v Int), [Clause (Either v Int)])
tseitinHelper (Var x) = return (Literal True (Left x), [])
tseitinHelper (Const bool) = do
  newLit <- freshVar
  return (Literal bool newLit, [Clause [Literal True newLit]])
tseitinHelper (Not f) = do
  (Literal polarity var, clauses) <- tseitinHelper f
  return (Literal (not polarity) var, clauses)
tseitinHelper (And f1 f2) = do
  (a, aClauses) <- tseitinHelper f1
  (b, bClauses) <- tseitinHelper f2
  newLit <- freshVar
  let t = Literal True newLit
  return (t, [
    Clause [negateLiteral t, a],
    Clause [negateLiteral t, b],
    Clause [t, negateLiteral a, negateLiteral b]
    ] ++ aClauses ++ bClauses)
tseitinHelper (Or f1 f2) = do
  (a, aClauses) <- tseitinHelper f1
  (b, bClauses) <- tseitinHelper f2
  newLit <- freshVar
  let t = Literal True newLit
  return (t, [
    Clause [negateLiteral t, a, b],
    Clause [negateLiteral a, t],
    Clause [negateLiteral b, t]
    ] ++ aClauses ++ bClauses)
tseitinHelper (Xor f1 f2) = do
  (a, aClauses) <- tseitinHelper f1
  (b, bClauses) <- tseitinHelper f2
  newLit <- freshVar
  let t = Literal True newLit
  return (t, [
    Clause [negateLiteral a, negateLiteral b, negateLiteral t],
    Clause [a, b, negateLiteral t],
    Clause [a, negateLiteral b, t],
    Clause [negateLiteral a, b, t]
    ] ++ aClauses ++ bClauses)
tseitinHelper (Maj f1 f2 f3) = do
  (a, aClauses) <- tseitinHelper f1
  (b, bClauses) <- tseitinHelper f2
  (c, cClauses) <- tseitinHelper f3
  newLit <- freshVar
  let t = Literal True newLit
  return (t, [
    Clause [negateLiteral t, a, b],
    Clause [negateLiteral t, a, c],
    Clause [negateLiteral t, b, c],
    Clause [negateLiteral a, negateLiteral b, t],
    Clause [negateLiteral a, negateLiteral c, t],
    Clause [negateLiteral b, negateLiteral c, t]
    ] ++ aClauses ++ bClauses ++ cClauses)

tseitin :: Formula v -> CNF (Either v Int)
tseitin f = CNF $ concat $ evalState (mapM encodeConjunct (conjuncts f)) 0

convertClause :: Formula v -> Maybe [Literal v]
convertClause (Or f1 f2) = (++) <$> convertClause f1 <*> convertClause f2
convertClause (Var v) = Just [Literal True v]
convertClause (Not (Var v)) = Just [Literal False v]
convertClause (Not (And f1 f2)) = (++) <$> convertClause (Not f1) <*> convertClause (Not f2)
convertClause (Not (Not f)) = convertClause f
convertClause _ = Nothing

conjuncts :: Formula v -> [Formula v]
conjuncts (And f1 f2) = conjuncts f1 ++ conjuncts f2
conjuncts (Not (Or f1 f2)) = conjuncts (Not f1) ++ conjuncts (Not f2)
conjuncts (Not (Not f)) = conjuncts f
conjuncts f = [f]

encodeConjunct :: Formula v -> State Int [Clause (Either v Int)]
encodeConjunct f =
  case convertClause f of
    Just clause -> return [Clause $ map (fmap Left) clause]
    Nothing -> do
      (topLiteral, clauses) <- tseitinHelper f
      return $ clauses ++ [Clause [topLiteral]]


prove :: (Ord v) => Formula v -> Maybe [Literal v]
prove claim = removeTseitinVars <$> dpll (tseitin (Not claim))
  where
    removeTseitinVars x = [Literal polarity v | Literal polarity (Left v) <- x]

encodeDimacs :: (Ord v) => CNF v -> ([[Int]], Map.Map Int v)
encodeDimacs formula@(CNF clauses) = (map encodeClause clauses, Map.fromList $ map swap $ Map.toList vToInt)
  where
    variables = Set.fromList $ cnfVariables formula
    vToInt = Map.fromList $ zip (Set.toAscList variables) [1..]
    encodeClause (Clause literals) = map encodeLiteral literals
    encodeLiteral (Literal polarity var) = let n = vToInt Map.! var in if polarity then n else -n

decodeDimacs :: Map.Map Int v -> [[Int]] -> CNF v
decodeDimacs intToVar clauses = CNF $ map decodeClause clauses
  where decodeClause literals = Clause $ map (decodeDimacsLiteral intToVar) literals

decodeDimacsLiteral :: Map.Map Int v -> Int -> Literal v
decodeDimacsLiteral intToVar n = let var = intToVar Map.! abs n
                                 in Literal (n > 0) var

implies :: Formula v -> Formula v -> Formula v
implies a b = Or b (Not a)

iff :: Formula v -> Formula v -> Formula v
iff a b = Not (Xor a b)

allTrue :: [Formula v] -> Formula v
allTrue [] = Const True
allTrue xs = foldr1 And xs

anyTrue :: [Formula v] -> Formula v
anyTrue [] = Const False
anyTrue xs = foldr1 Or xs
