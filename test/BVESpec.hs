{-# OPTIONS_GHC -Wno-name-shadowing #-}
module BVESpec where

import Test.Hspec
import Test.QuickCheck
import Data.Set (Set)
import qualified Data.Set as Set
import Control.Monad
import Data.Maybe

import BVE
import qualified Rup
import qualified Cdcl

arbitraryLiteral :: Int -> Gen Int
arbitraryLiteral nVars = oneof [choose (-nVars, -1), choose (1, nVars)]

easyCnf :: Gen [[Int]]
easyCnf = do
  nVars <- sized $ \max -> choose (1, max)
  cnf <- listOf (resize 5 $ listOf1 (arbitraryLiteral nVars))
  emptyClause <- frequency [(15, pure False), (1, pure True)]
  if emptyClause
     then shuffle ([]:cnf)
     else return cnf

arbitrary3Sat :: Gen [[Int]]
arbitrary3Sat = do
  nVars <- sized $ \size -> return (max 5 size)
  nClauses <- choose (round $ fromIntegral nVars * (3.2::Double), nVars * 5)
  clauses <- replicateM nClauses $ replicateM 3 $ arbitraryLiteral nVars
  nUnitClauses <- frequency [(10, pure 0), (1, pure 1), (2, pure 2)]
  unitClauses <- replicateM nUnitClauses (replicateM 1 $ arbitraryLiteral nVars)
  return $ clauses ++ unitClauses

genFormula :: Gen Formula
genFormula = listToFormula <$> oneof [easyCnf, arbitrary3Sat]

shrinkSet :: Ord a => (a -> [a]) -> Set a -> [Set a]
shrinkSet shr = map Set.fromList . shrinkList shr . Set.toList

shrinkFormula :: Formula -> [Formula]
shrinkFormula = shrinkSet (shrinkSet shrinkNothing)

nVars :: Formula -> Int
nVars formula = fromMaybe 0 $ Set.lookupMax $ Set.map abs $ Set.unions formula

checkModel :: Formula -> Set Int -> Bool
checkModel formula model = all (clauseSatisfied model) formula

formulaToList :: Formula -> [[Int]]
formulaToList = Set.toList . Set.map Set.toList

cdcl :: Int -> Formula -> Maybe [Int]
cdcl nVars formula = Cdcl.cdcl nVars (formulaToList formula)

runRup :: Formula -> [Clause] -> Either (Int, [Int]) ()
runRup claim proof = Rup.runRup (formulaToList claim) (map Set.toList proof)

spec :: Spec
spec = describe "BVE" $ do
    it "RUP" $ checkCoverage $ withMaxSize 50 $ forAllShrink genFormula shrinkFormula $ \original -> do
      let (rup, stack, simplified) = simplify original
      cover 10 (not (null rup)) "RUPed something" $
        cover 10 (not (null stack)) "Eliminated something" $
          counterexample (show ("rup:", rup, "simplified:", simplified, "stack:", stack)) $ do
            -- every clause in the simplified formula should be in the original formula or the RUP
            simplified `shouldSatisfy` (`Set.isSubsetOf` Set.union (Set.fromList rup) original)
            runRup original rup `shouldBe` Right ()
            case (cdcl (nVars original) original, cdcl (nVars original) simplified) of
              (Nothing, Nothing) -> return ()
              (Nothing, Just _) -> expectationFailure "Original unsat, simplified sat"
              (Just _, Nothing) -> expectationFailure "Original sat, simplified unsat"
              (Just _, Just model) -> do
                let reconstructed = reconstruct stack (Set.fromList model)
                reconstructed `shouldSatisfy` checkModel original

    it "RUP order correctness" $ do
      -- Regression test that a resolvent comes before the clauses it
      -- strengthens. You need two resolvents on the same variable that differ
      -- in the polarity of one literal, with the rest of one contained in the
      -- other, and that variable has to be picked before other ones. The
      -- proceeding property checks this more robustly.
      let original = listToFormula [[1,2,3], [-1,2,4], [1,-2,4,5], [-1,-2,3,5], [-3,-4], [-3,-5], [-4,-5]]
          (rup, _, _) = simplify original
      runRup original rup `shouldBe` Right ()

    it "lemmas are resolvents of previous clauses" $
      withMaxSize 10 $ forAllShrink genFormula shrinkFormula $ \original -> do
        let (rup, _, _) = simplify original
        checkResolutionProof original rup `shouldBe` Right ()


-- Left is the first lemma that is not a resolvent of the claim or previous lemmas
checkResolutionProof :: Formula -> RUP -> Either Clause ()
checkResolutionProof = foldM_ run
  where run known lemma
          | or [isResolvent p q lemma | p <- Set.toList known, q <- Set.toList known] = Right (Set.insert lemma known)
          | otherwise = Left lemma

-- is lemma a resolvent of p and q
isResolvent :: Clause -> Clause -> Clause -> Bool
isResolvent p q lemma = any isPivot p
  where isPivot pivot = neg pivot `Set.member` q && lemma == Set.delete pivot p <> Set.delete (neg pivot) q
