module Main (main) where

import qualified Data.ByteString.Char8 as BS
import System.Environment (getArgs)
import System.Exit (die)
import qualified Data.Set as Set
import Control.Monad

import Dimacs (parseDimacs)
import qualified BVE

main :: IO ()
main = do
  args <- getArgs
  path <- case args of
    [path] -> return path
    _ -> die "usage: simplify FILE.cnf"
  (nVars, clauses) <- parseDimacs <$> BS.readFile path
  let (rup, stack, formula) = BVE.simplify (BVE.listToFormula clauses)
  putStrLn $ unwords ["p", "cnf", show nVars, show (Set.size formula)]
  putStrLn $ unwords ["c", show (length rup), show (length stack)]  -- just force evaluation
  forM_ formula $ \clause ->
    putStrLn $ unwords $ map show (Set.toList clause) ++ ["0"]
