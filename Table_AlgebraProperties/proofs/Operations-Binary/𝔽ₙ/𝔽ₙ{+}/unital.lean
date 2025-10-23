import Mathlib.Algebra.Field.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Nat.Parity

variable {F : Type*} [Field F] [Fintype F] [CharP F p] [Fact (p ≠ 2)]

-- Define the proposition
theorem add_self_eq_iff_eq {a b : F} : a + a = b + b ↔ a = b := by
  constructor
  · intro h
    -- Add -b to both sides
    have h_sub : a + a - (b + b) = 0 := by
      rw [h, sub_self]
    -- Factor out the 2 (using characteristic ≠ 2)
    rw [← two_mul, ← two_mul, ← mul_sub] at h_sub
    -- Since 2 ≠ 0 and F is a field, we can cancel it
    exact mul_eq_zero.mp h_sub |>.resolve_right (Ne.symm (CharP.cast_ne_zero F p))
  · intro h
    -- If a = b, then a + a = b + b by substitution
    rw [h]
