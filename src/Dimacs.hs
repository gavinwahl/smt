module Dimacs where

import qualified Data.IntSet as IS
import Data.STRef
import Data.Array.ST
import Control.Monad.ST
import Control.Monad (forM, forM_, when)
import Control.Applicative ((<|>))


dpll :: Int -> [[Int]] -> Maybe [Int]
dpll nVars clauses = case unitPropagation nVars clauses of
     Nothing -> Nothing
     Just (forced, simplified, Just nextBranch) -> dpllInner nVars nextBranch forced simplified
     Just (forced, _, Nothing) -> Just forced


dpllInner :: Int -> Int -> [Int] -> [[Int]] -> Maybe [Int]
dpllInner nVars nextBranch forced simplified = branch nextBranch <|> branch (negate nextBranch)
  where branch literal = fmap (forced++) (dpll nVars ([literal]:simplified))


buildUnitPropagationState :: Int -> [[Int]] -> ST s (STArray s Int IS.IntSet, STArray s Int IS.IntSet, STRef s [Int])
buildUnitPropagationState nVars clauseList = do
  clauses  <- newArray_ (0, length clauseList - 1)
  incidence <- newArray (-nVars, nVars) IS.empty
  unitQueue <- newSTRef []

  forM_ (zip [0..] clauseList) $ \(i, clause) -> do
    let clauseSet = IS.fromList clause
    writeArray clauses i clauseSet
    when (IS.size clauseSet == 1) $ modifySTRef' unitQueue (i:)
    forM_ clause $ \lit -> do
      modifyArray' incidence lit (IS.insert i)

  return (clauses, incidence, unitQueue)

unitPropagation :: Int -> [[Int]] -> Maybe ([Int], [[Int]], Maybe Int)
unitPropagation nVars clauseList
  | any null clauseList = Nothing
  | otherwise = runST $ do
    (clauses, incidence, unitQueue) <- buildUnitPropagationState nVars clauseList
    forced <- newSTRef []

    let
      -- An empty set marks a satisfied clause
      deleteClause i = do
          clause <- readArray clauses i
          writeArray clauses i IS.empty
          forM_ (IS.toList clause) $ \lit -> do
            modifyArray' incidence lit (IS.delete i)

      removeLiteral lit = do
          clauseIndices <- readArray incidence lit
          results <- forM (IS.toList clauseIndices) $ \i -> do
            modifyArray' clauses i (IS.delete lit)
            newClause <- readArray clauses i
            when (IS.size newClause == 1) $ modifySTRef' unitQueue (i:)
            return $ IS.null newClause
          -- The literal is false, so no clause contains it
          writeArray incidence lit IS.empty
          -- a clause emptied by removing a literal is a conflict
          return $ or results

      chooseNextBranch v
          | v > nVars = return Nothing
          | otherwise = do
              positiveEmpty <- IS.null <$> readArray incidence v
              negativeEmpty <- IS.null <$> readArray incidence (-v)
              if positiveEmpty && negativeEmpty
                 then chooseNextBranch (v + 1)
                 else return $ Just v

      loop = do
          pending <- readSTRef unitQueue
          case pending of
              [] -> return False
              (i:is) -> do
                  writeSTRef unitQueue is
                  clause <- readArray clauses i
                  if IS.null clause
                    then loop
                    else do
                      let lit = IS.findMin clause
                      satisfied <- readArray incidence lit
                      forM_ (IS.toList satisfied) deleteClause
                      modifySTRef' forced (lit:)
                      conflict <- removeLiteral (negate lit)
                      if conflict
                         then return True
                         else loop

    conflict <- loop

    if conflict
       then return Nothing
       else do
            finalClauses <- getElems clauses
            finalForced <- readSTRef forced
            nextBranch <- chooseNextBranch 1

            return $ Just (
                reverse finalForced,
                map IS.toList (filter (not . isSatisfied) finalClauses),
                nextBranch
              )
  where isSatisfied = IS.null
