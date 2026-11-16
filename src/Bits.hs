module Bits where

import Data.Bits (testBit)

import Smt

constantWord :: Int -> Int -> [Formula v]
constantWord bits x = [Const (testBit x i) | i <- [0..bits - 1]]

symbolicWord :: Int -> String -> [Formula String]
symbolicWord bits base = [Var (base ++ show i) | i <- [0..bits - 1]]

iff :: Formula v -> Formula v -> Formula v
iff a b = Or (And a b) (And (Not a) (Not b))

xor :: Formula v -> Formula v -> Formula v
xor a b = Not (iff a b)

implies :: Formula v -> Formula v -> Formula v
implies a b = Or b (Not a)

fullAdder :: Formula v -> Formula v -> Formula v -> (Formula v, Formula v)
fullAdder a b cin = (out, cout)
  where out = a `xor` b `xor` cin
        cout = Or (And a b) (And cin (a `xor` b))


add :: [Formula v] -> [Formula v] -> [Formula v]
add a b = addc a b (Const False)
  where addc [] [] _ = []
        addc (x:xs) (y:ys) cin = let (out, cout) = fullAdder x y cin
                                  in out : addc xs ys cout
        addc _ _ _ = error "add: words must be of equal length"

wordToInt :: Env v -> [Formula v] -> Int
wordToInt env word = sum $ zipWith (\bit i -> bit * 2 ^ i) (map (\x -> fromEnum $ eval x env) word) [(0::Int)..]

wordsEqual :: [Formula v] -> [Formula v] -> Formula v
wordsEqual x y = if length x /= length y
                    then error "wordsEqual: words must be of equal length"
                    else foldr And (Const True) $ zipWith iff x y

wordAnd :: [Formula v] -> [Formula v] -> [Formula v]
wordAnd x y = if length x /= length y
                 then error "wordAnd: words must be of equal length"
                 else zipWith And x y

wordExactlyOne :: [Formula v] -> Formula v
wordExactlyOne xs = foldr Or (Const False)
  [
    foldr And (xs !! i) [Not (xs !! j) | j <- [0..length xs - 1], j /= i]
      | i <- [0..length xs - 1]
  ]
