module Dimacs where

import qualified Data.IntSet as IS
import Data.STRef
import Data.Array.ST
import Data.Array.Unsafe (unsafeFreeze)
import Data.Array.Unboxed
import Control.Monad.ST
import Control.Monad
import Data.List


buildDpllState :: Int -> [[Int]] -> ST s (Array Int [Int], Array Int [Int], Stack s)
buildDpllState nVars clauseList = do
  (clauses :: STArray s Int [Int]) <- newArray (0, length clauseList - 1) []
  (occurrences :: STArray s Int [Int]) <- newArray (-nVars, nVars) []
  -- Up to one literal per clause, because several clauses can make the same
  -- literal unit before it's assigned, plus 1 for the decision.
  (queue :: Stack s) <- newStack (length clauseList + 1)

  forM_ (zip [0..] clauseList) $ \(i, clause) -> do
    -- The counters count each occurrence, so a repeated literal would be
    -- counted twice.
    let clause' = nub clause
    writeArray clauses i clause'
    case clause' of
      [u] -> push queue u
      _  -> return ()
    forM_ clause' $ \lit -> do
      modifyArray' occurrences lit (i:)

  clauses' <- unsafeFreeze clauses
  occurrences <- unsafeFreeze occurrences
  return (clauses', occurrences, queue)


dpll :: Int -> [[Int]] -> Maybe [Int]
dpll nVars clauseList
  | any null clauseList = Nothing
  | otherwise = runST $ do
      (clauses, occurrences, queue :: Stack s) <- buildDpllState nVars clauseList
      -- variable -> -1, 0, 1
      (assignment :: STUArray s Int Int) <- newArray (1, nVars) (0::Int)
      (trueCount :: STUArray s Int Int) <- newArray (0, length clauses - 1) (0::Int)
      (falseCount :: STUArray s Int Int) <- newArray (0, length clauses - 1) (0::Int)
      trail <- newStack nVars

      let literalValue l = do
            sign <- readArray assignment (abs l)
            return $ signum l * sign

          assign lit = do
            value <- literalValue lit
            case value of
              1 -> return True  -- already true
              -1 -> return False  -- already false, conflict
              _ -> do
                    writeArray assignment (abs lit) $ signum lit
                    push trail lit
                    forM_ (occurrences ! lit) $ \c -> do
                      modifyArray' trueCount c (+1)
                    -- visit every clause even after a conflict, because
                    -- unassign will decrement them all
                    foldM (\ok c -> (ok &&) <$> falsify c) True (occurrences ! negate lit)

          falsify c = do
            modifyArray' falseCount c (+1)
            false <- readArray falseCount c
            true <- readArray trueCount c
            let size = length (clauses ! c)
            if true > 0 || false < size - 1 then return True
            else if false == size then return False
            else queueUnassigned c >> return True

          queueUnassigned c = do
            let findUnassigned [] = error "a unit clause must have exactly one unassigned literal"
                findUnassigned (x:xs) = do
                    val <- literalValue x
                    if val == 0 then return x else findUnassigned xs
            unassigned <- findUnassigned (clauses ! c)
            push queue unassigned

          propagate = do
            pending <- pop queue
            case pending of
                Just lit -> do
                  ok <- assign lit
                  if ok then
                    propagate
                  else do
                    clear queue
                    return False
                Nothing -> return True

          undoTo mark = do
            h <- height trail
            when (h > mark) $ do
              popped <- pop trail
              case popped of
                Just lit -> unassign lit >> undoTo mark
                Nothing -> error "the trail is shorter than the mark"

          unassign lit =do
            writeArray assignment (abs lit) 0
            forM_ (occurrences ! lit) $ \clausIdx -> do
              modifyArray' trueCount clausIdx (subtract 1)
            forM_ (occurrences ! (-lit)) $ \clausIdx -> do
              modifyArray' falseCount clausIdx (subtract 1)

          search = do
            ok <- propagate
            if Prelude.not ok then return False else do
                nextBranch <- chooseNextBranch 1
                case nextBranch of
                  Nothing -> return True
                  Just v -> tryLiteral v `orM` tryLiteral (negate v)

          tryLiteral lit = do
            mark <- height trail
            push queue lit
            found <- search
            unless found (undoTo mark)
            return found

          chooseNextBranch v
              | v > nVars = return Nothing
              | otherwise = do
                  assignmentVal <- literalValue v
                  if assignmentVal == 0
                     then return $ Just v
                     else chooseNextBranch (v + 1)

      ok <- search
      if ok
        then do
          satisfying <- toList trail
          return $ Just satisfying
        else
          return Nothing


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

orM :: Monad m => m Bool -> m Bool -> m Bool
orM a b = a >>= \found -> if found then return True else b

data Stack s = Stack { items :: STUArray s Int Int, size :: STRef s Int }

newStack :: Int -> ST s (Stack s)
newStack capacity = do
  items <- newArray (0, capacity - 1) 0
  size <- newSTRef 0
  return $ Stack { items, size }

push :: Stack s -> Int -> ST s ()
push stack x = do
  sz <- readSTRef (size stack)
  writeArray (items stack) sz x
  writeSTRef (size stack) (sz + 1)

pop :: Stack s -> ST s (Maybe Int)
pop stack = do
  sz <- readSTRef (size stack)
  if sz == 0
    then return Nothing
    else do
      let newSize = sz - 1
      x <- readArray (items stack) newSize
      writeSTRef (size stack) newSize
      return (Just x)

height :: Stack s -> ST s Int
height stack = readSTRef (size stack)

clear :: Stack s -> ST s ()
clear stack = writeSTRef (size stack) 0

toList :: Stack s -> ST s [Int]
toList stack = do
  sz <- readSTRef (size stack)
  forM [0..sz-1] $ \i -> readArray (items stack) i
