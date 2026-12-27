import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Algebra.CharP.Basic

section finite_field

variable {F : Type*} [Field F] [Fintype F]

-- Proving for addition
-- Case: Non-characteristic 2
theorem add_eq_iff_eq (a b : F) : a + a = b + b ↔ a = b := by
  -- This theorem is true if characteristic of the field is not 2
  by_cases h : (2 : F) = 0
  · -- If characteristic is 2, any a and b will satisfy the equation
    have : ∀ x : F, x + x = 0 := fun x => by simp [h]
    simp [this]
  · -- Otherwise, we solve for a = b
    constructor
    · intro h_eq
      have : 2 * a = 2 * b := by rw [← two_mul, ← two_mul, h_eq]
      exact mul_left_cancel₀ (by rwa [Ne.def, (by norm_num : (2 : F) ≠ 0]) this
    · intro h; rw [h]

end finite_field

-- Proving for multiplication
-- Case: General field
theorem mul_eq_iff_eq_or_neg_eq (a b : F) : a^2 = b^2 ↔ a = b ∨ a = -b := by
  -- Rearrange the equation
  constructor
  · intro h
    by_cases h_eq : a = b
    · left; exact h_eq
    · right
      have : a^2 = (-b)^2 := by rw [neg_sq, h]
      exact eq_of_sq_eq_sq (ne_of_apply_ne _ h_eq) this
  · rintro (h | h)
    · rw [h]
    · rw [h, neg_sq]
