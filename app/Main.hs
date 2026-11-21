module Main (main) where

import Control.Monad (unless)
import qualified Data.ByteString.Char8 as BS
import qualified Data.IntSet as IntSet
import Data.List (sortOn)
import System.Environment (getArgs)
import System.Exit (ExitCode (..), die, exitWith)

import Dimacs (parseDimacs)
import Dpll (dpll)
import Cdcl (cdcl)

-- | Solves the DIMACS CNF file named by the argument and prints the result in the
-- SAT competition's output format.
-- The exit code is 10 for satisfiable and 20 for unsatisfiable, as other solvers' are.
main :: IO ()
main = do
  args <- getArgs
  path <- case args of
    [path] -> return path
    _ -> die "usage: sat FILE.cnf"
  (nVars, clauses) <- parseDimacs <$> BS.readFile path
  case cdcl nVars clauses of
    Nothing -> do
      putStrLn "s UNSATISFIABLE"
      exitWith (ExitFailure 20)
    Just model -> do
      let trueLiterals = IntSet.fromList model
      unless (all (any (`IntSet.member` trueLiterals)) clauses) $
        die "dpll returned a model that falsifies a clause"
      putStrLn "s SATISFIABLE"
      putStrLn ("v " ++ unwords (map show (sortOn abs model)) ++ " 0")
      exitWith (ExitFailure 10)
