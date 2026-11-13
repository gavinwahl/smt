module Smt where
import Data.List (nub, find)
import Control.Monad (replicateM)
import Data.Maybe
import Control.Applicative ((<|>))

data Formula = Var String
             | Not Formula
             | And Formula Formula
             | Or Formula Formula
             | Const Bool
             deriving (Eq, Show)

type Env = String -> Bool

eval :: Formula -> Env -> Bool
eval (Var x) env = env x
eval (Not f) env = not (eval f env)
eval (And f1 f2) env = eval f1 env && eval f2 env
eval (Or f1 f2) env = eval f1 env || eval f2 env
eval (Const b) _ = b

variables :: Formula -> [String]
variables (Var x) = [x]
variables (Not f) = variables f
variables (And f1 f2) = nub $ variables f1 ++ variables f2
variables (Or f1 f2) = nub $ variables f1 ++ variables f2
variables (Const _) = []

assignments :: [String] -> [[(String, Bool)]]
assignments xs = map (zip xs) bools
  where n = length xs
        bools = replicateM n [True, False]

solve :: Formula -> Maybe [(String, Bool)]
solve f = find (eval f . assignmentToEnv) allAssignments
  where allAssignments = assignments (variables f)

assignmentToEnv :: [(String, Bool)] -> Env
assignmentToEnv assignment x = fromJust $ lookup x assignment


data Literal = Literal Bool String
    deriving (Eq, Show)

newtype Clause = Clause [Literal]
    deriving (Eq, Show)

newtype CNF = CNF [Clause]
    deriving (Eq, Show)

cnfToFormula :: CNF -> Formula
cnfToFormula (CNF []) = Const True
cnfToFormula (CNF clauses) = foldr1 And (map clauseToFormula clauses)
    where clauseToFormula (Clause []) = Const False
          clauseToFormula (Clause literals) = foldr1 Or (map literalToFormula literals)
          literalToFormula (Literal True x) = Var x
          literalToFormula (Literal False x) = Not (Var x)

cnfVariables :: CNF -> [String]
cnfVariables (CNF clauses) = nub $ concatMap clauseVariables clauses
    where clauseVariables (Clause literals) = map literalVariable literals
          literalVariable (Literal _ x) = x

cnfEval :: CNF -> Env -> Bool
cnfEval (CNF clauses) env = all clauseEval clauses
    where clauseEval (Clause literals) = any literalEval literals
          literalEval (Literal polarity x) = env x == polarity

literalAssign :: Literal -> CNF -> CNF
literalAssign literal@(Literal polarity var) (CNF clauses) =
    CNF $ map removeNegation (filter (not . satisfied) clauses)
  where
    satisfied (Clause literals) = literal `elem` literals
    removeNegation (Clause literals) = Clause $ filter (/= Literal (not polarity) var) literals


dpll :: CNF -> Maybe [Literal]
dpll formula
  | any isEmpty clauses = Nothing
  | (var : _) <- cnfVariables simplified = branch (Literal True var) <|> branch (Literal False var)
  | otherwise = Just forced
  where branch literal = fmap ((literal:forced)++) (dpll (literalAssign literal simplified))
        isEmpty (Clause literals) = null literals
        (forced, simplified@(CNF clauses)) = unitPropagation formula


dpllAssignmentToEnv :: [Literal] -> Env
dpllAssignmentToEnv assignment x = case find (\(Literal _ var) -> var == x) assignment of
    Just (Literal polarity _) -> polarity
    Nothing -> False -- doesn't matter


unitPropagation :: CNF -> ([Literal], CNF)
unitPropagation formula@(CNF clauses)
  | Just (Clause [literal]) <- find isUnitClause clauses =
    let (forced, simplified) = unitPropagation (literalAssign literal formula)
    in (literal:forced, simplified)
  | otherwise = ([], formula)


hasUnitClause :: CNF -> Bool
hasUnitClause (CNF clauses) = any isUnitClause clauses

isUnitClause :: Clause -> Bool
isUnitClause (Clause [_]) = True
isUnitClause _ = False
