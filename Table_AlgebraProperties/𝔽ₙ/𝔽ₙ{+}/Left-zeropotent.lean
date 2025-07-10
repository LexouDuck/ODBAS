import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

lemma b_add_two_a_eq_two_a (n : ℕ) (a b : ZMod n) : (b + (a + a)) = (a + a) ↔ b = 0 := by
  constructor
  · intro h
    -- Subtract (a + a) from both sides using add_sub_cancel_left and rewrite
    rw [← add_sub_cancel_left b (a + a), h]
    simp
  · intro h
    -- Substitute b = 0 and simplify
    rw [h, zero_add]
