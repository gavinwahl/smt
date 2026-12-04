module UnionFind (
  UnionFind, empty, find, equivalent, union, classes, isWellFormed
) where

import qualified Data.Map as Map


data UnionFind a = UnionFind (Map.Map a a) (Map.Map a Int)
  deriving (Show)

empty :: UnionFind a
empty = UnionFind Map.empty Map.empty

find :: (Ord a) => a -> UnionFind a -> a
find x uf@(UnionFind m _) | Just parent <- Map.lookup x m = find parent uf
                          | otherwise = x

equivalent :: (Ord a) => a -> a -> UnionFind a -> Bool
equivalent x y uf = find x uf == find y uf

union :: (Ord a) => a -> a -> UnionFind a -> UnionFind a
union x y uf@(UnionFind m sizes)
    | xRep == yRep = uf
    | otherwise = UnionFind newMap newSizes
  where xRep = find x uf
        yRep = find y uf
        xSize = Map.findWithDefault 1 xRep sizes
        ySize = Map.findWithDefault 1 yRep sizes
        (child, parent) = if xSize > ySize then (yRep, xRep) else (xRep, yRep)
        newMap = Map.insert child parent m
        newSizes = Map.insert parent (xSize + ySize) $ Map.delete child sizes

classes :: (Ord a) => [a] -> UnionFind a -> [[a]]
classes elements uf = Map.elems $ Map.fromListWith (++) pairs
  where pairs = map (\x -> (find x uf, [x])) elements


isWellFormed :: (Ord a) => UnionFind a -> Bool
isWellFormed uf = not (doesKeyMapToItself uf) && areSizesRoots uf && maxDepthLessThanLogN uf && classSizesMatch uf

doesKeyMapToItself :: (Ord a) => UnionFind a -> Bool
doesKeyMapToItself (UnionFind m _) = any (\(k, v) -> k == v) (Map.toList m)

areSizesRoots :: (Ord a) => UnionFind a -> Bool
areSizesRoots (UnionFind m sizes) = all (\k -> not (Map.member k m)) (Map.keys sizes)

depth :: (Ord a) => a -> UnionFind a -> Int
depth x uf@(UnionFind m _) | Just parent <- Map.lookup x m = 1 + depth parent uf
                           | otherwise = 0

maxDepthLessThanLogN :: (Ord a) => UnionFind a -> Bool
maxDepthLessThanLogN uf@(UnionFind m sizes) = all (\x -> depth x uf < classSizeLog x) (Map.elems m)
 where classSizeLog x = floor $ logBase 2.0 ((fromIntegral $ sizes Map.! find x uf)::Float)

classSizesMatch :: (Ord a) => UnionFind a -> Bool
classSizesMatch uf@(UnionFind m sizes) = all (\cls -> all (\x -> length cls == sizes Map.! find x uf) cls) $ classes elements uf
  where elements = Map.keys m ++ Map.keys sizes
