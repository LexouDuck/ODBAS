{-# OPTIONS --safe --without-K #-}

module binary.bool.and where

open import Data.Bool using (_∧_; true; false)
open import Data.Bool.Properties using (∧-assoc; ∧-comm; ∧-idem)
open import Relation.Binary.PropositionalEquality using (refl)
open import Relation.Nullary using (¬_)
open import Binary

associative : Associative _∧_
associative = ∧-assoc

commutative : Commutative _∧_
commutative = ∧-comm

idempotent : Idempotent _∧_
idempotent = ∧-idem

left-cancellative : ¬ LeftCancellative _∧_
left-cancellative h with h false true false refl
... | ()
