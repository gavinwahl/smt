module Main (main) where

import Sudoku

-- | Reads a grid from standard input and prints its solution.
main :: IO ()
main = do
  grid <- parseGrid <$> getContents
  putStr (maybe "no solution\n" showGrid (solveGrid grid))
