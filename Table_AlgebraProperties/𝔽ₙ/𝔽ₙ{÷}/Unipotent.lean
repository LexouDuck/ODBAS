import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Field.Defs
import Mathlib.FieldTheory.Finite.Basic

-- A unipotent element: (x - 1)^m = 0 for some m > 0
def IsUnipotent {R : Type*} [Ring R] (x : R) : Prop :=
  ∃ m : ℕ, m > 0 ∧ (x - 1)^m = 0

variable {p : ℕ} [Fact p.Prime]

-- In a finite field, the only unipotent element is 1.
lemma unipotent_eq_one (x : ZMod p) (h : IsUnipotent x) : x = 1 := by
  rcases h with ⟨m, hm_pos, hpow⟩
  -- In a field, the only nilpotent element is 0
  have : x - 1 = 0 := by
    apply pow_eq_zero hpow
  simp at this

-- Division theorem, expressed in terms of unipotence:
theorem division_unipotent (a b : ZMod p) (ha : a ≠ 0) (hb : b ≠ 0) :
    IsUnipotent (a / a) ∧ IsUnipotent (b / b) := by
  constructor
  · use 1
    constructor
    · exact Nat.one_pos
    · simp [div_self ha]
  · use 1
    constructor
    · exact Nat.one_pos
    · simp [div_self hb]
