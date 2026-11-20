module Rup where

import Dimacs
import Control.Monad


runRup :: [[Int]] -> [[Int]] -> Either (Int, [Int]) ()
runRup claim proof = foldM_ run claim (zip [(0::Int)..] proof)
  where nVars = maximum (0:map abs (concat (claim ++ proof)))
        run clauses (proofIndex, proofClause) =
          case unitPropagation nVars (negativeClauses proofClause ++ clauses) of
            Nothing -> Right (proofClause:clauses)
            Just _ -> Left (proofIndex, proofClause)


negativeClauses :: [Int] -> [[Int]]
negativeClauses = map (\lit -> [negate lit])
