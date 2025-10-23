import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Field.Defs
import Mathlib.FieldTheory.Finite.Basic

-- Right-zeropotence: x^m = 0 for some m > 0
def IsRightZeropotent {R : Type*} [Ring R] (x : R) : Prop :=
  ∃ m : ℕ, m > 0 ∧ x ^ m = 0

variable {p : ℕ} [Fact p.Prime]

-- In a field, the only right-zeropotent element is 0
lemma rightZeropotent_eq_zero (x : ZMod p) (h : IsRightZeropotent x) : x = 0 := by
  rcases h with ⟨m, hm_pos, hpow⟩
  have : x = 0 := pow_eq_zero hpow
  exact this

-- Division result is NOT right-zeropotent (except trivially when denominator is 0)
theorem division_not_rightZeropotent (a : ZMod p) (ha : a ≠ 0) :
    ¬ IsRightZeropotent (a / a) := by
  intro h
  rcases h with ⟨m, hm_pos, hpow⟩
  have h1 : a / a = 1 := div_self ha
  rw [h1, one_pow] at hpow
  simp at hpow

    -- This should be a contradiction because `a * a = b⁻¹ * b⁻¹` is not generally true.
    exact not_exists.mp (Field.exists_nonzero (a * a = b⁻¹ * b⁻¹)),
  },

  -- Conclude that the assumption leads to a contradiction
  exact h_contradiction,
end
