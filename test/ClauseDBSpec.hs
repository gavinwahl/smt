module ClauseDBSpec where

import Test.Hspec
import Test.QuickCheck
import Control.Monad
import qualified Data.Vector.Unboxed as VU
import Data.List
import GHC.Exts (RealWorld)

import ClauseDB
import Lits


data DBOp = AddClause [Int]
          | DeleteClause Int
    deriving (Show)

instance Arbitrary DBOp where
    arbitrary = frequency [
        (3, AddClause . map getNonZero <$> arbitrary),
        (1, DeleteClause . getNonNegative <$> arbitrary)
      ]
    shrink (AddClause lits) = AddClause . map getNonZero <$> shrink (map NonZero lits)
    shrink (DeleteClause i) = DeleteClause . getNonNegative <$> shrink (NonNegative i)

clauseIdxs :: ClauseDB RealWorld -> IO [ClauseIdx]
clauseIdxs = fmap reverse . foldClausesM (\acc idx _ _ -> return (idx : acc)) []

dimacsToLit :: [[Int]] -> [[Lit]]
dimacsToLit = map (map fromDimacs)

spec :: Spec
spec = describe "ClauseDB" $ do
  it "toList" $ do
      let cnf = dimacsToLit [[1], [2, 3]]
      db <- buildClauseDb cnf
      clauseDbToList db `shouldReturn` cnf

  it "delete" $ do
      let cnf = dimacsToLit [[1], [2, 3]]
      db <- buildClauseDb cnf
      c:_ <- clauseIdxs db
      deleteClause db c
      clauseDbToList db `shouldReturn` dimacsToLit [[2, 3]]

  it "find unit clauses" $ do
      let cnf = dimacsToLit [[1], [2, 3], [4]]
      db <- buildClauseDb cnf
      units <- findUnitClauses db
      sort (map snd units) `shouldBe` map fromDimacs [1, 4]

  it "adds and deletes" $ property $ \(initial::[[Int]]) (ops::[DBOp]) -> do
      db <- buildClauseDb (dimacsToLit initial)
      let check model = do
                    getClauseCount db `shouldReturn` length model
                    clauseDbToList db `shouldReturn` dimacsToLit (map snd model)
          step model op = do
                    model' <- apply model op
                    check model'
                    return model'
          apply model (AddClause lits) = do
                    vec <- VU.thaw $ VU.fromList $ map fromDimacs lits
                    clauseIdx <- addClause db vec 1
                    return (model ++ [(clauseIdx, lits)])
          apply model (DeleteClause i)
                    | null model = return model
                    | otherwise = do
                        let target = i `mod` length model
                            (clauseIdx, expectedClause) = model !! target
                            (left, right) = splitAt target model
                        clause <- borrowClause db clauseIdx
                        frozenClause <- VU.freeze clause
                        VU.toList frozenClause `shouldBe` map fromDimacs expectedClause
                        deleteClause db clauseIdx
                        return (left ++ drop 1 right)
      live <- clauseIdxs db
      let initialModel = zip live (map nub initial)
      check initialModel
      expected <- foldM step initialModel ops
      check expected
