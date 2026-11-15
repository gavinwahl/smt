module Smt where
import Data.List (nub, find, intercalate)
import Control.Monad (replicateM, forM, forM_, when, unless)
import Data.Maybe
import Control.Applicative ((<|>))
import Control.Monad.State
import Debug.Trace (traceShow, traceShowM)
import qualified Data.Map as Map
import Data.Tuple (swap)
import Data.STRef
import qualified Data.IntSet as IS
import Data.Array.ST
import Control.Monad.ST


data Formula v = Var v
             | Not (Formula v)
             | And (Formula v) (Formula v)
             | Or (Formula v) (Formula v)
             | Const Bool
             deriving (Eq)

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
instance ShowVariable v => Show (Formula v) where
  showsPrec _ (Var x) = showString (showVariable x)
  showsPrec _ (Const b) = showString (if b then "true" else "false")
  showsPrec _ (Not f) = showChar '!' . showsPrec 3 f
  showsPrec d (And a b) = showParen (d > 2) $ showsPrec 2 a . showString " && " . showsPrec 2 b
  showsPrec d (Or a b) = showParen (d > 1) $ showsPrec 1 a . showString " || " . showsPrec 1 b

type Env v = v -> Bool

eval :: Formula v -> Env v -> Bool
eval (Var x) env = env x
eval (Not f) env = not (eval f env)
eval (And f1 f2) env = eval f1 env && eval f2 env
eval (Or f1 f2) env = eval f1 env || eval f2 env
eval (Const b) _ = b

variables :: (Eq v) => Formula v -> [v]
variables (Var x) = [x]
variables (Not f) = variables f
variables (And f1 f2) = nub $ variables f1 ++ variables f2
variables (Or f1 f2) = nub $ variables f1 ++ variables f2
variables (Const _) = []

assignments :: [v] -> [[(v, Bool)]]
assignments xs = map (zip xs) bools
  where n = length xs
        bools = replicateM n [True, False]

solve :: (Eq v) => Formula v -> Maybe [(v, Bool)]
solve = listToMaybe . solutions

solutions :: (Eq v) => Formula v -> [[(v, Bool)]]
solutions f = filter (eval f . assignmentToEnv) allAssignments
  where allAssignments = assignments (variables f)

assignmentToEnv :: (Eq v) => [(v, Bool)] -> Env v
assignmentToEnv assignment x = fromJust $ lookup x assignment

data Literal v = Literal Bool v
    deriving (Eq)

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
cnfToFormula (CNF []) = Const True
cnfToFormula (CNF clauses) = foldr1 And (map clauseToFormula clauses)
    where clauseToFormula (Clause []) = Const False
          clauseToFormula (Clause literals) = foldr1 Or (map literalToFormula literals)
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


dpll :: (Eq v, Ord v) => CNF v -> Maybe [Literal v]
dpll formula
  | any isEmpty clauses = Nothing
  | otherwise = if null variables then Just forced else let var = minimum variables in
               branch (Literal True var) <|> branch (Literal False var)
  where branch literal = fmap ((literal:forced)++) (dpll (literalAssign literal simplified))
        isEmpty (Clause literals) = null literals
        (forced, simplified@(CNF clauses)) = let result = unitPropagation formula
                                                in result
        variables = cnfVariables simplified


dpllAssignmentToEnv :: (Eq v) => [Literal v] -> Env v
dpllAssignmentToEnv assignment x = case find (\(Literal _ var) -> var == x) assignment of
    Just (Literal polarity _) -> polarity
    Nothing -> False -- doesn't matter


{-
 -unitPropagation :: (Eq v) => CNF v -> ([Literal v], CNF v)
 -unitPropagation formula@(CNF clauses)
 -  | Just (Clause [literal]) <- find isUnitClause clauses =
 -    let (forced, simplified) = unitPropagation (literalAssign literal formula)
 -    in (literal:forced, simplified)
 -  | otherwise = ([], formula)
 -}
unitPropagation :: (Ord v) => CNF v -> ([Literal v], CNF v)
unitPropagation formula = runST $ do
  clauses <- newClauses
  incidence <- newIncidence
  singletons <- newSingletons
  forced <- newSTRef []

  let
    deleteClause i = do
        clause <- readArray clauses i
        writeArray clauses i IS.empty
        forM_ (IS.toList clause) $ \lit -> do
          modifyArray incidence lit (IS.delete i)

    removeLiteral lit = do
        clauseIndices <- readArray incidence lit
        results <- forM (IS.toList clauseIndices) $ \i -> do
          modifyArray clauses i (IS.delete lit)
          newClause <- readArray clauses i
          when (IS.size newClause == 1) $ modifySTRef singletons (i:)
          return $ IS.size newClause == 0
        return $ or results

    loop = do
        pending <- readSTRef singletons
        case pending of
            [] -> return False
            (i:is) -> do
                writeSTRef singletons is
                clause <- readArray clauses i
                conflict <-
                      if IS.size clause == 1 then do
                        let lit = IS.findMin clause
                        satisfied <- readArray incidence lit
                        forM_ (IS.toList satisfied) deleteClause
                        modifySTRef forced (lit:)
                        removeLiteral (negate lit)
                      else do
                        return False
                if conflict
                   then return True
                   else loop

  conflicts <- forM (zip [0..] clauseList) $ \(i, clause) -> do
    let clauseSet = IS.fromList clause
    when (IS.size clauseSet == 1) $ modifySTRef singletons (i:)
    forM_ clause $ \lit -> do
      modifyArray incidence lit (IS.insert i)
    return $ IS.size clauseSet == 0

  conflict <- if or conflicts then return True else loop

  finalClauses <- getElems clauses
  finalForced <- readSTRef forced
  return (
    map (processLiteral intToV) finalForced,
    if conflict
       then CNF [Clause []]
       else
        intsToCanonical (map IS.toList $ filter (not . IS.null) finalClauses) intToV
    )
  where
    (clauseList, intToV) = canonicalToInts formula
    newClauses :: ST s (STArray s Int IS.IntSet)
    newClauses = newListArray (0, length clauseList - 1) (map IS.fromList clauseList)
    newIncidence :: ST s (STArray s Int IS.IntSet)
    newIncidence = newArray (-Map.size intToV, Map.size intToV) IS.empty
    newSingletons :: ST s (STRef s [Int])
    newSingletons = newSTRef []



hasUnitClause :: CNF v -> Bool
hasUnitClause (CNF clauses) = any isUnitClause clauses

isUnitClause :: Clause v -> Bool
isUnitClause (Clause [_]) = True
isUnitClause _ = False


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

tseitin :: Formula v -> CNF (Either v Int)
tseitin f = CNF (finalClauses ++ [Clause [topLiteral]])
  where (topLiteral, finalClauses) = evalState (tseitinHelper f) 0


prove :: (Eq v, Ord v) => Formula v -> Maybe (Env v)
prove claim  = case dpll (tseitin (Not claim)) of
                Nothing -> Nothing
                Just assignments -> Just $ dpllAssignmentToEnv assignments . Left


canonicalToInts :: (Eq v, Ord v) => CNF v -> ([[Int]], Map.Map Int v)
canonicalToInts (CNF clauses) = (result, Map.fromList $ map swap $ Map.toList vToInt)
  where
    (result, vToInt) = runState (mapM processClause clauses) Map.empty
    processClause :: (Ord v) => Clause v -> State (Map.Map v Int) [Int]
    processClause (Clause literals) = mapM processLiteral literals

    processLiteral :: (Ord v) => Literal v -> State (Map.Map v Int) Int
    processLiteral (Literal polarity var) = do
      numbers <- get
      n <- case Map.lookup var numbers of
        Nothing -> do
          let n = Map.size numbers + 1
          put $ Map.insert var n numbers
          return n
        Just val -> return val
      return $ if polarity then n else -n

intsToCanonical :: (Ord v) => [[Int]] -> Map.Map Int v -> CNF v
intsToCanonical clauses intToVar = CNF $ map processClause clauses
  where processClause literals = Clause $ map (processLiteral intToVar) literals

processLiteral intToVar n = let var = fromJust $ Map.lookup (abs n) intToVar
                   in Literal (n > 0) var
