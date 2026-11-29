module Main (main) where

import Control.Monad (forM_, unless)
import qualified Data.ByteString.Char8 as BS
import qualified Data.IntSet as IntSet
import Data.List (sortOn)
import System.Environment (getArgs)
import System.Exit (ExitCode (..), die, exitWith)

import Dimacs (parseDimacs)
import Cdcl (cdclStats)
import Counters (Counter)

-- | With one argument, solves that DIMACS CNF file and prints the result in the
-- SAT competition's output format.
-- The exit code is 10 for satisfiable and 20 for unsatisfiable, as other solvers' are.
--
-- With several arguments, solves each file in turn and prints one line per file.
-- A profile of that run covers all of the files.
main :: IO ()
main = do
  args <- getArgs
  case args of
    [] -> die "usage: sat FILE.cnf..."
    [path] -> do
      (result, counters) <- solveFile path
      printCounters counters
      case result of
        Nothing -> do
          putStrLn "s UNSATISFIABLE"
          exitWith (ExitFailure 20)
        Just model -> do
          putStrLn "s SATISFIABLE"
          putStrLn ("v " ++ unwords (map show (sortOn abs model)) ++ " 0")
          exitWith (ExitFailure 10)
    paths -> forM_ paths $ \path -> do
      (result, counters) <- solveFile path
      printCounters counters
      putStrLn (path ++ ": " ++ maybe "UNSATISFIABLE" (const "SATISFIABLE") result)

printCounters :: [(Counter, Int)] -> IO ()
printCounters counters = forM_ counters $ \(counter, value) ->
                            putStrLn $ "c " ++ show counter ++ " " ++ show value

-- | The model of the DIMACS CNF file at the path, or Nothing if it is unsatisfiable.
solveFile :: FilePath -> IO (Maybe [Int], [(Counter, Int)])
solveFile path = do
  (nVars, clauses) <- parseDimacs <$> BS.readFile path
  let (result, counters) = cdclStats nVars clauses
  forM_ result $ \model -> do
    let trueLiterals = IntSet.fromList model
    unless (all (any (`IntSet.member` trueLiterals)) clauses) $
      die "cdcl returned a model that falsifies a clause"
  return (result, counters)
