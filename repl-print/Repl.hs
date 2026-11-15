{-# LANGUAGE UndecidableInstances #-}
module Repl (ReplPrint (replPrint)) where

-- | Prints a value in ghci. A list prints one element per line.
class ReplPrint a where
  replPrint :: a -> IO ()

instance {-# OVERLAPPABLE #-} Show a => ReplPrint a where
  replPrint = print

instance Show a => ReplPrint [a] where
  replPrint [] = putStrLn "[]"
  replPrint (x : xs) = do
    putStrLn ("[ " ++ show x)
    mapM_ (\y -> putStrLn (", " ++ show y)) xs
    putStrLn "]"

-- | A String prints on one line, not one character per line.
instance {-# OVERLAPPING #-} ReplPrint String where
  replPrint = print
