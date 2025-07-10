import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.CharP.Basic

variable {α : Type*} [Field α]

theorem char_two_iff_add_self_eq_zero : (∀ a : α, a + a = 0) ↔ CharP α 2 := by
  constructor
  · -- (→) If a + a = 0 for all a, then CharP α 2
    intro h
    -- Show that 2 = 0 in α by evaluating 1 + 1
    apply CharP.of_two_eq_zero
    calc
      (2 : α) = 1 + 1 := by norm_num
      _ = 0 := h 1
  · -- (←) If CharP α 2, then a + a = 0 for all a
    intro h a
    -- 2 • a = 0 in char 2, and 2 • a = a + a in a field
    rw [← two_smul α a]
    exact CharP.cast_eq_zero (R := α) 2
