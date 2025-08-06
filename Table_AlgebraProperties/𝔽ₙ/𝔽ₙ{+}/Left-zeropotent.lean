import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

lemma b_add_two_a_eq_two_a (n : ℕ) (a b : ZMod n) : b + (a + a) = a + a ↔ b = 0 := by
  constructor
  · intro h
    -- Subtract (a + a) from both sides
    rw [← add_left_inj (a + a)] at h
    exact h
  · intro h
    -- Substitute b = 0 and simplify
    rw [h, zero_add]
