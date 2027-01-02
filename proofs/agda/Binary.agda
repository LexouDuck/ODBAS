{-# OPTIONS --safe --without-K #-}

-- Properties of an operation _∙_ : S → S → S: the "binary" kind.
-- Same names and meanings as proofs/lean/Odbas/Binary.lean; add the others as needed.

module Binary where

open import Data.Product using (Σ-syntax; _×_)
open import Data.Sum using (_⊎_)
open import Relation.Binary.PropositionalEquality using (_≡_)

-- ∃!
Unique : {S : Set} → (S → Set) → Set
Unique {S} P = Σ[ x ∈ S ] (P x × (∀ y → P y → y ≡ x))

module _ {S : Set} (_∙_ : S → S → S) where

  Neutral : S → Set
  Neutral e = ∀ a → (a ∙ e ≡ a) × (e ∙ a ≡ a)

  Closed : Set
  Closed = ∀ a b → Σ[ c ∈ S ] (a ∙ b ≡ c)

  Unital : Set
  Unital = Unique (λ e → ∀ a → (a ∙ e ≡ a) × (e ∙ a ≡ a))

  LeftUnital : Set
  LeftUnital = Unique (λ e → ∀ a → e ∙ a ≡ a)

  RightUnital : Set
  RightUnital = Unique (λ e → ∀ a → a ∙ e ≡ a)

  Inversible : Set
  Inversible = Σ[ e ∈ S ] (Neutral e × (∀ a → Σ[ b ∈ S ] ((a ∙ b ≡ e) × (b ∙ a ≡ e))))

  LeftInversible : Set
  LeftInversible = Σ[ e ∈ S ] (Neutral e × (∀ a → Σ[ b ∈ S ] (b ∙ a ≡ e)))

  RightInversible : Set
  RightInversible = Σ[ e ∈ S ] (Neutral e × (∀ a → Σ[ b ∈ S ] (a ∙ b ≡ e)))

  WeaklyInversible : Set
  WeaklyInversible = Σ[ e ∈ S ] (((∀ a → e ∙ a ≡ a) ⊎ (∀ a → a ∙ e ≡ a)) × (∀ a → Σ[ b ∈ S ] ((a ∙ b ≡ e) × (b ∙ a ≡ e))))

  LeftCancellative : Set
  LeftCancellative = ∀ a b c → a ∙ b ≡ a ∙ c → b ≡ c

  RightCancellative : Set
  RightCancellative = ∀ a b c → b ∙ a ≡ c ∙ a → b ≡ c

  Associative : Set
  Associative = ∀ a b c → (a ∙ b) ∙ c ≡ a ∙ (b ∙ c)

  Flexible : Set
  Flexible = ∀ a b → (a ∙ b) ∙ a ≡ a ∙ (b ∙ a)

  Commutative : Set
  Commutative = ∀ a b → a ∙ b ≡ b ∙ a

  LeftInvolutory : Set
  LeftInvolutory = ∀ a b → a ∙ (a ∙ b) ≡ b

  Semisymmetric : Set
  Semisymmetric = ∀ a b → (a ∙ b) ∙ a ≡ b

  Centerless : Set
  Centerless = Σ[ e ∈ S ] (Neutral e × (∀ z → (∀ a → z ∙ a ≡ a ∙ z) → z ≡ e))

  Absorbant : Set
  Absorbant = Σ[ z ∈ S ] (∀ a → (a ∙ z ≡ z) × (z ∙ a ≡ z))

  LeftAbsorbant : Set
  LeftAbsorbant = Σ[ z ∈ S ] (∀ a → z ∙ a ≡ z)

  RightAbsorbant : Set
  RightAbsorbant = Σ[ z ∈ S ] (∀ a → a ∙ z ≡ z)

  Idempotent : Set
  Idempotent = ∀ a → a ∙ a ≡ a

  Conservative : Set
  Conservative = ∀ a b → (a ∙ b ≡ a) ⊎ (a ∙ b ≡ b)

  LeftRegular : Set
  LeftRegular = ∀ a b → (a ∙ b) ∙ a ≡ a ∙ b

  Unipotent : Set
  Unipotent = ∀ a b → a ∙ a ≡ b ∙ b

  LeftZeropotent : Set
  LeftZeropotent = ∀ a b → b ∙ (a ∙ a) ≡ a ∙ a

  RightZeropotent : Set
  RightZeropotent = ∀ a b → (a ∙ a) ∙ b ≡ a ∙ a

  WellDefined : Set
  WellDefined = ∀ a b c d → a ≡ c → b ≡ d → a ∙ b ≡ c ∙ d

  LeftUnar : Set
  LeftUnar = ∀ a b c → a ∙ b ≡ a ∙ c

  RightUnar : Set
  RightUnar = ∀ a b c → b ∙ a ≡ c ∙ a

  LeftZero : Set
  LeftZero = ∀ a b → a ∙ b ≡ a

  RightZero : Set
  RightZero = ∀ a b → a ∙ b ≡ b

  LeftAutodistributive : Set
  LeftAutodistributive = ∀ a b c → a ∙ (b ∙ c) ≡ (a ∙ b) ∙ (a ∙ c)

  RightAutodistributive : Set
  RightAutodistributive = ∀ a b c → (b ∙ c) ∙ a ≡ (b ∙ a) ∙ (c ∙ a)

  LeftAlternative : Set
  LeftAlternative = ∀ a b → (a ∙ a) ∙ b ≡ a ∙ (a ∙ b)

  RightAlternative : Set
  RightAlternative = ∀ a b → (b ∙ a) ∙ a ≡ b ∙ (a ∙ a)

  Moufang : Set
  Moufang = ∀ a b c → a ∙ (b ∙ (a ∙ c)) ≡ ((a ∙ b) ∙ a) ∙ c

  LeftSemimedial : Set
  LeftSemimedial = ∀ a b c → (a ∙ a) ∙ (b ∙ c) ≡ (a ∙ b) ∙ (a ∙ c)

  RightSemimedial : Set
  RightSemimedial = ∀ a b c → (b ∙ c) ∙ (a ∙ a) ≡ (b ∙ a) ∙ (c ∙ a)

  Medial : Set
  Medial = ∀ a b c d → (a ∙ b) ∙ (c ∙ d) ≡ (a ∙ c) ∙ (b ∙ d)

  JordanIdentity : Set
  JordanIdentity = ∀ a b → (a ∙ b) ∙ (a ∙ a) ≡ a ∙ (b ∙ (a ∙ a))

  Central : Set
  Central = ∀ a b c → (a ∙ b) ∙ (b ∙ c) ≡ b

  Regular : Set
  Regular = ∀ a → Σ[ x ∈ S ] ((a ∙ x) ∙ a ≡ a)

  UniquelyRegular : Set
  UniquelyRegular = ∀ a → Unique (λ x → ((a ∙ x) ∙ a ≡ a) × ((x ∙ a) ∙ x ≡ x))

  LeftDivisible : Set
  LeftDivisible = ∀ a b → Unique (λ x → x ∙ a ≡ b)

  RightDivisible : Set
  RightDivisible = ∀ a b → Unique (λ y → a ∙ y ≡ b)
