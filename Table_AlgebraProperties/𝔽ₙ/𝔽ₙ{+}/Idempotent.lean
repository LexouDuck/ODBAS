import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.CharP.Basic

variable {α : Type*} [Field α]

theorem char_two_iff_add_self_eq_zero : (∀ a : α, a + a = 0) ↔ CharP α 2 := by
  constructor
  · -- (→) If a + a = 0 for all a, then CharP α 2
    intro h
    -- To show CharP α 2, we need to show that (2 : α) = 0.
    apply CharP.of_two_eq_zero
    -- We use the hypothesis `h` with `a = 1`.
    -- Note that `(2 : α)` is defined as `1 + 1`.
    calc
      (2 : α) = 1 + 1 := by norm_num
      _ = 0 := h 1
  · -- (←) If CharP α 2, then a + a = 0 for all a
    intro h a
    -- In a field, `a + a` is equal to `2 * a`. The lemma for this is `two_mul`.
    rw [←two_mul]
    -- From the hypothesis `h : CharP α 2`, we know that the coercion of 2 to α is 0.
    -- We can use `rw` to substitute `(2 : α)` with `0`.
    rw [CharP.cast_eq_zero α 2]
    -- The goal is now `0 * a = 0`, which is true for any `a`.
    rw [zero_mul]
