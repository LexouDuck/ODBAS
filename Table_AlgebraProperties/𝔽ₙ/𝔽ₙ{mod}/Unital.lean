import Mathlib.Algebra.Field
import Mathlib.Data.Fintype.Basic

-- Define a finite field
variables {p : ℕ} [hp : Fact (Nat.Prime p)]

-- Open classical logic
open Classical

-- Define the field
instance Fp : Field (Fin p) :=
  FieldTheory.FiniteField (Fintype.fin p)

-- The additive identity for a field
lemma additive_identity (a : Fin p) : a + 0 = a :=
by simp [Fin.add_zero]

-- The uniqueness of the additive identity
lemma unique_additive_identity : ∃! e : Fin p, ∀ a : Fin p, a + e = a :=
begin
  use 0,
  split,
  { intros a, exact additive_identity a },
  { intros e he,
    -- Show that e must be 0
    apply Funext,
    intro a,
    have : a + e = a, by exact he a,
    exact Fin.ext this }
end

-- The multiplicative identity for a field (excluding zero)
lemma multiplicative_identity_nonzero (a : Fin p) (ha : a ≠ 0) : a * 1 = a :=
by simp [Fin.mul_one]

-- The uniqueness of the multiplicative identity
lemma unique_multiplicative_identity_nonzero : ∃! e : Fin p, ∀ a : Fin p, a ≠ 0 → a * e = a :=
begin
  use 1,
  split,
  { intros a ha, exact multiplicative_identity_nonzero a ha },
  { intros e he,
    -- Show that e must be 1
    apply Funext,
    intro a,
    have : a * e = a, by exact he a,
    exact Fin.ext this }
end
