{-# OPTIONS --safe --without-K #-}

module binary.nat.add where

open import Data.Nat using (_+_)
open import Data.Nat.Properties using (+-assoc; +-comm; +-cancelˡ-≡)
open import Relation.Nullary using (¬_)
open import Binary

associative : Associative _+_
associative = +-assoc

commutative : Commutative _+_
commutative = +-comm

idempotent : ¬ Idempotent _+_
idempotent h with h 1
... | ()

left-cancellative : LeftCancellative _+_
left-cancellative a b c = +-cancelˡ-≡ a
