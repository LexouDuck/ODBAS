{-# OPTIONS --safe --without-K #-}

-- Properties of an operation _∙_ : S → S → S: the "binary" kind.
-- Same names and meanings as proofs/lean/Odbas/Binary.lean; add the others as needed.

module Binary where

open import Data.Product using (Σ-syntax; _×_)
open import Relation.Binary.PropositionalEquality using (_≡_)

module _ {S : Set} (_∙_ : S → S → S) where

  Associative : Set
  Associative = ∀ a b c → (a ∙ b) ∙ c ≡ a ∙ (b ∙ c)

  Commutative : Set
  Commutative = ∀ a b → a ∙ b ≡ b ∙ a

  Idempotent : Set
  Idempotent = ∀ a → a ∙ a ≡ a

  LeftCancellative : Set
  LeftCancellative = ∀ a b c → a ∙ b ≡ a ∙ c → b ≡ c

  Absorbant : Set
  Absorbant = Σ[ z ∈ S ] (∀ a → (a ∙ z ≡ z) × (z ∙ a ≡ z))
