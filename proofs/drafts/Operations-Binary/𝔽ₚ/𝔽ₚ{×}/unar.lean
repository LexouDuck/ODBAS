import Mathlib.Algebra.Field
import Mathlib.Data.Finset.Basic
import Mathlib.Tactic

-- Assume we have a finite field F with a multiplication operation
variables {F : Type*} [Field F] {a b c : F}

-- Define the propositions
def prop1 : Prop := a * b = a * c
def prop2 : Prop := b * a = c * a

-- Prove that if a ≠ 0, then b = c
lemma if_a_nonzero_then_b_eq_c (h1 : a ≠ 0) (h2 : prop1) : b = c :=
begin
  -- Given condition a * b = a * c
  -- Divide both sides by a
  have h : a * b = a * c := h2,
  -- Use field properties to cancel a
  exact (mul_left_cancel h1 h).symm,
end

-- Prove that if a ≠ 0, then b = c using prop2
lemma if_a_nonzero_then_b_eq_c_from_prop2 (h1 : a ≠ 0) (h2 : prop2) : b = c :=
begin
  -- Given condition b * a = c * a
  -- We know a ≠ 0, so we can safely divide both sides by a
  have h : b * a = c * a := h2,
  -- Use field properties to cancel a
  exact (mul_right_cancel h1 h).symm,
end

-- Proofs when a = 0
lemma zero_case (h1 : a = 0) : prop1 ∧ prop2 :=
begin
  -- If a = 0, both sides of prop1 and prop2 will be zero
  split;
  simp [h1],
end
