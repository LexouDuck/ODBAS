{-# OPTIONS --safe --without-K #-}

-- What is about all booleans can be decided by trying them: "associative = decide", or
-- "idempotent = refute" when it is false. Agda finds the instances that it takes by itself.

module Decide where

open import Data.Bool using (Bool; true; false; T; not)
import Data.Bool.Properties as Bool
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum using (_⊎_; inj₁; inj₂; [_,_])
open import Relation.Binary.PropositionalEquality using (_≡_)
open import Relation.Nullary using (Dec; yes; no; ¬_; does)
open import Relation.Nullary.Decidable using (toWitness; toWitnessFalse; True; False)

instance
  equal : {a b : Bool} → Dec (a ≡ b)
  equal {a} {b} = a Bool.≟ b

  both : {A B : Set} → ⦃ Dec A ⦄ → ⦃ Dec B ⦄ → Dec (A × B)
  both ⦃ yes a ⦄ ⦃ yes b ⦄ = yes (a , b)
  both ⦃ no ¬a ⦄ = no λ x → ¬a (proj₁ x)
  both ⦃ yes _ ⦄ ⦃ no ¬b ⦄ = no λ x → ¬b (proj₂ x)

  either : {A B : Set} → ⦃ Dec A ⦄ → ⦃ Dec B ⦄ → Dec (A ⊎ B)
  either ⦃ yes a ⦄ = yes (inj₁ a)
  either ⦃ no _ ⦄ ⦃ yes b ⦄ = yes (inj₂ b)
  either ⦃ no ¬a ⦄ ⦃ no ¬b ⦄ = no [ ¬a , ¬b ]

  implies : {A B : Set} → ⦃ Dec A ⦄ → ⦃ Dec B ⦄ → Dec (A → B)
  implies ⦃ _ ⦄ ⦃ yes b ⦄ = yes λ _ → b
  implies ⦃ yes a ⦄ ⦃ no ¬b ⦄ = no λ f → ¬b (f a)
  implies ⦃ no ¬a ⦄ ⦃ no _ ⦄ = yes λ a → contradicts (¬a a)
    where
    open import Data.Empty using (⊥; ⊥-elim)
    contradicts : ∀ {C : Set} → ⊥ → C
    contradicts = ⊥-elim

  all : {P : Bool → Set} → ⦃ ∀ {b} → Dec (P b) ⦄ → Dec (∀ b → P b)
  all {P} ⦃ d ⦄ with d {true} | d {false}
  ... | yes t | yes f = yes λ { true → t ; false → f }
  ... | no ¬t | _ = no λ p → ¬t (p true)
  ... | yes _ | no ¬f = no λ p → ¬f (p false)

  some : {P : Bool → Set} → ⦃ ∀ {b} → Dec (P b) ⦄ → Dec (Σ Bool P)
  some {P} ⦃ d ⦄ with d {true} | d {false}
  ... | yes t | _ = yes (true , t)
  ... | no _ | yes f = yes (false , f)
  ... | no ¬t | no ¬f = no λ { (true , t) → ¬t t ; (false , f) → ¬f f }

decide : {P : Set} → ⦃ d : Dec P ⦄ → {_ : True d} → P
decide ⦃ d ⦄ {t} = toWitness {Q = d} t

refute : {P : Set} → ⦃ d : Dec P ⦄ → {_ : False d} → ¬ P
refute ⦃ d ⦄ {f} = toWitnessFalse {Q = d} f
