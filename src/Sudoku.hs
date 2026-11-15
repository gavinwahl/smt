module Sudoku (Grid, Placement (..), sudokuCNF, solveGrid, assignmentGrid, parseGrid, showGrid) where

import Data.Char (digitToInt, intToDigit, isDigit, isSpace)
import Data.List (intercalate, tails)
import qualified Data.Map as Map
import Smt

-- | Rows top to bottom, each listing its squares left to right. 0 is a blank square.
type Grid = [[Int]]

-- | Placement row column digit: the digit is in that square. Each number is 1 to 9.
data Placement = Placement Int Int Int
  deriving (Eq, Ord)

{-
 -instance ShowVariable Placement where
 -  showVariable (Placement r c d) = "r" ++ show r ++ "c" ++ show c ++ "=" ++ show d
 -}

digits :: [Int]
digits = [1 .. 9]

-- | Satisfiable exactly by the solutions of the grid.
-- Every square holds exactly one digit, every row, column and box holds each digit exactly once,
-- and the given digits are in their squares.
sudokuCNF :: Grid -> CNF Placement
sudokuCNF grid = CNF (concatMap exactlyOne (squares ++ rows ++ columns ++ boxes) ++ givens)
  where
    squares = [[Placement r c d | d <- digits] | r <- digits, c <- digits]
    rows = [[Placement r c d | c <- digits] | r <- digits, d <- digits]
    columns = [[Placement r c d | r <- digits] | c <- digits, d <- digits]
    boxes = [[Placement r c d | r <- band, c <- stack] | band <- chunksOf 3 digits, stack <- chunksOf 3 digits, d <- digits]
    givens = [Clause [Literal True (Placement r c d)] | (r, row) <- zip digits grid, (c, d) <- zip digits row, d /= 0]

-- | One clause for "at least one", and one clause for each pair for "not both".
exactlyOne :: [v] -> [Clause v]
exactlyOne vs =
  Clause (map (Literal True) vs) : [Clause [Literal False a, Literal False b] | (a : rest) <- tails vs, b <- rest]

-- | The first solution `dpll` finds, or Nothing when the grid has none.
solveGrid :: Grid -> Maybe Grid
solveGrid = fmap assignmentGrid . dpll . sudokuCNF

-- | The grid with the digit of each true literal in its square. A square with no true literal is blank.
assignmentGrid :: [Literal Placement] -> Grid
assignmentGrid literals = [[Map.findWithDefault 0 (r, c) placed | c <- digits] | r <- digits]
  where placed = Map.fromList [((r, c), d) | Literal True (Placement r c d) <- literals]

-- | Reads 81 squares and ignores whitespace. A digit 1 to 9 is a given. `.` or `0` is a blank.
parseGrid :: String -> Grid
parseGrid text
  | length squares /= 81 = error ("a sudoku has 81 squares, this one has " ++ show (length squares))
  | otherwise = chunksOf 9 (map square squares)
  where
    squares = filter (not . isSpace) text
    square '.' = 0
    square c
      | isDigit c = digitToInt c
      | otherwise = error ("not a square: " ++ show c)

-- | Nine lines of squares, with a space between boxes and a blank line between bands of boxes.
-- A blank square is `.`, the same as in 'parseGrid'.
showGrid :: Grid -> String
showGrid grid = unlines (intercalate [""] (chunksOf 3 (map showRow grid)))
  where
    showRow row = unwords (map (map square) (chunksOf 3 row))
    square 0 = '.'
    square d = intToDigit d

chunksOf :: Int -> [a] -> [[a]]
chunksOf _ [] = []
chunksOf n xs = take n xs : chunksOf n (drop n xs)
