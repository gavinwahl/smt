module Circuit where

import qualified Prelude
import Prelude hiding (and, or, not)
import Data.IntMap.Strict (IntMap)
import qualified Data.IntMap.Strict as IntMap
import Data.IntSet (IntSet)
import qualified Data.IntSet as IS
import qualified Data.Map.Strict as StrictMap
import qualified Data.IntMap.Lazy as IML
import Control.Monad.State
import Control.Monad
import qualified Dimacs
import Data.Maybe (mapMaybe)
import Data.Tuple (swap)
import Data.Bits (testBit)

import qualified Smt


data Key = AndKey Lit Lit | XorKey Lit Lit | MajKey Lit Lit Lit
  deriving (Eq, Ord, Show)

newtype Lit = Lit { getLit :: Int }
  deriving (Eq, Ord, Show)

data BuildState = BuildState {
  lastVariable :: Int,
  nodes :: StrictMap.Map Key Lit,
  reverseNodes :: IntMap Key,
  variables :: StrictMap.Map String Lit
} deriving (Show)

type Build = State BuildState

true :: Lit
true = Lit 1

false :: Lit
false = Lit (-1)

freshBuildState :: BuildState
freshBuildState = BuildState {
  lastVariable = 1, -- 1 is reserved for true
  nodes = StrictMap.empty,
  reverseNodes = IntMap.empty,
  variables = StrictMap.empty
}

freshLit :: Build Lit
freshLit = do
  modify (\st -> st { lastVariable = lastVariable st + 1 })
  gets (Lit . lastVariable)

variableOf :: Lit -> Lit
variableOf (Lit x) = Lit (abs x)

variable :: String -> Build Lit
variable name = do
  existing <- gets (StrictMap.lookup name . variables)
  case existing of
    Just var -> return var
    Nothing -> do
      lit <- freshLit
      modify $ \st -> st { variables = StrictMap.insert name lit (variables st) }
      return lit

not :: Lit -> Lit
not = Lit . negate . getLit

iff :: Lit -> Lit -> Build Lit
iff x y = xor x (not y)

makeNode :: Key -> Build Lit
makeNode key = do
  existingKey <- gets (StrictMap.lookup key . nodes)
  case existingKey of
    Just x -> return x
    Nothing -> do
      lit <- freshLit
      modify $ \st -> st {
        nodes = StrictMap.insert key lit (nodes st),
        reverseNodes = IntMap.insert (getLit lit) key (reverseNodes st)
      }
      return lit

and :: Lit -> Lit -> Build Lit
and a b
  | variableOf b < variableOf a = and b a
  | a == true = return b
  | a == false = return false
  | a == b = return a
  | a == not b = return false
  | otherwise = makeNode (AndKey a b)

xor :: Lit -> Lit -> Build Lit
xor a b
  | variableOf b < variableOf a = xor b a
  | a == false = return b
  | a == true = return (not b)
  | a == b = return false
  | a == not b = return true
  | otherwise = do
      lit <- makeNode (XorKey (variableOf a) (variableOf b))
      if (getLit a < 0) /= (getLit b < 0)
        then return $ not lit
        else return lit

maj :: Lit -> Lit -> Lit -> Build Lit
maj a b c
  | variableOf b < variableOf a = maj b a c
  | variableOf c < variableOf b = maj a c b
  | a == false = and b c
  | a == true = or b c
  | a == b = return a
  | b == c = return b
  | a == not b = return c
  | b == not c = return a
  | otherwise = makeNode (MajKey a b c)


or :: Lit -> Lit -> Build Lit
or a b = not <$> and (not a) (not b)

circuitClauses :: Build Lit -> [[Int]]
circuitClauses build = clausesFor lit finalState
  where
    (lit, finalState) = runState build freshBuildState

clausesFor :: Lit -> BuildState -> [[Int]]
clausesFor root finalState = [[1], [getLit root]] ++ evalState (visit root) IS.empty
  where
    visit :: Lit -> State IntSet [[Int]]
    visit lit = do
      alreadySeen <- gets (IS.member (getLit (variableOf lit)))
      if alreadySeen
        then return []
        else case IntMap.lookup (getLit $ variableOf lit) (reverseNodes finalState) of
            Nothing -> return []
            Just node -> do
              modify (IS.insert (getLit $ variableOf lit))
              children <- mapM visit (outgoingEdges node)
              return $ tseitinClauses (variableOf lit) node ++ concat children


outgoingEdges :: Key -> [Lit]
outgoingEdges (AndKey a b) = [a, b]
outgoingEdges (XorKey a b) = [a, b]
outgoingEdges (MajKey a b c) = [a, b, c]


tseitinClauses :: Lit -> Key -> [[Int]]
tseitinClauses t (AndKey a b) = map stripLits [
          [not t, a],
          [not t, b],
          [t, not a, not b]
      ]
tseitinClauses t (XorKey a b) = map stripLits [
          [not a, not b, not t],
          [a, b, not t],
          [a, not b, t],
          [not a, b, t]
      ]
tseitinClauses t (MajKey a b c) = map stripLits [
          [not t, a, b],
          [not t, a, c],
          [not t, b, c],
          [t, not a, not b],
          [t, not a, not c],
          [t, not b, not c]
      ]

stripLits :: [Lit] -> [Int]
stripLits = map getLit

solveCircuit :: Build Lit -> Maybe [(String, Bool)]
solveCircuit build = formatSolution <$> Dimacs.dpll (lastVariable finalState) (clausesFor rootLit finalState)
  where
    (rootLit, finalState) = runState build freshBuildState
    formatSolution :: [Int] -> [(String, Bool)]
    formatSolution solution = mapMaybe (variableValue $ IS.fromList solution) (StrictMap.toList (variables finalState))
    variableValue :: IntSet -> (String, Lit) -> Maybe (String, Bool)
    variableValue litSet (name, lit) =
        let isTrue = IS.member (getLit lit) litSet
            isFalse = IS.member (getLit (not lit)) litSet
        in if isTrue then Just (name, True)
           else if isFalse then Just (name, False)
           else Nothing


fromFormula :: Smt.Formula String -> Build Lit
fromFormula (Smt.Const True) = return true
fromFormula (Smt.Const False) = return false
fromFormula (Smt.Var name) = variable name
fromFormula (Smt.Not f) = not <$> fromFormula f
fromFormula (Smt.And a b) = join $ and <$> fromFormula a <*> fromFormula b
fromFormula (Smt.Or a b) = join $ or <$> fromFormula a <*> fromFormula b
fromFormula (Smt.Xor a b) = join $ xor <$> fromFormula a <*> fromFormula b
fromFormula (Smt.Maj a b c) = join $ maj <$> fromFormula a <*> fromFormula b <*> fromFormula c


evalCircuit :: Build a -> Smt.Env String -> (a, Lit -> Bool)
evalCircuit build env = (result, value)
  where
    (result, finalState) = runState build freshBuildState
    variableNames = StrictMap.fromList (map swap (StrictMap.toList (variables finalState)))
    values = IML.fromList $ (1, True):[(var, evalVar var) | var <- [2..(lastVariable finalState)]]
    value :: Lit -> Bool
    value lit
      | getLit lit < 0 = Prelude.not (value (not lit))
      | otherwise = values IML.! getLit lit
    evalVar :: Int -> Bool
    evalVar var
      | Just name <- StrictMap.lookup (Lit var) variableNames = env name
      | otherwise = evalNode $ reverseNodes finalState IntMap.! var
    evalNode :: Key -> Bool
    evalNode (AndKey a b) = value a && value b
    evalNode (XorKey a b) = value a /= value b
    evalNode (MajKey a b c) = length (filter id [value a, value b, value c]) >= 2

evalBit :: Build Lit -> Smt.Env String -> Bool
evalBit build env = value result
  where (result, value) = evalCircuit build env

evalWord :: Build [Lit] -> Smt.Env String -> Int
evalWord build env = sum $ zipWith (\lit i -> fromEnum (value lit) * 2 ^ i) lits [(0::Int)..]
  where (lits, value) = evalCircuit build env

fullAdder :: Lit -> Lit -> Lit -> Build (Lit, Lit)
fullAdder a b cin = do
  a'b <- xor a b
  out <- xor a'b cin
  cout <- maj a b cin
  return (out, cout)

add :: [Lit] -> [Lit] -> Build [Lit]
add a b = addc a b false
  where addc [] [] _ = return []
        addc (x:xs) (y:ys) cin = do
          (out, cout) <- fullAdder x y cin
          rest <- addc xs ys cout
          return (out : rest)
        addc _ _ _ = error "add: words must be of equal length"

wordsEqual :: [Lit] -> [Lit] -> Build Lit
wordsEqual x y = if length x /= length y
                    then error "wordsEqual: words must be of equal length"
                    else zipWithM iff x y >>= allTrue

allTrue :: [Lit] -> Build Lit
allTrue = foldM and true

constantWord :: Int -> Int -> [Lit]
constantWord bits x = [(if testBit x i then true else false) | i <- [0..bits - 1]]


symbolicWord :: Int -> String -> Build [Lit]
symbolicWord bits base = forM [0..bits - 1] (\i -> variable (base ++ "." ++ show i))


infix 4 .==
(.==) :: Build [Lit] -> Build [Lit] -> Build Lit
x .== y = join (liftA2 wordsEqual x y)

infix 4 ./=
(./=) :: Build [Lit] -> Build [Lit] -> Build Lit
x ./= y = not <$> (x .== y)

infixl 6 .+
(.+) :: Build [Lit] -> Build [Lit] -> Build [Lit]
x .+ y = join (liftA2 add x y)
