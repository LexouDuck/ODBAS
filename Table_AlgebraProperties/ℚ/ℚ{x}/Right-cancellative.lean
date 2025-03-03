import Mathlib.Data.Rat.Basic


def right_cancellative (G : Type) (op : G → G → G) : Prop :=
  ∀ a b c : G, op a c = op b c → a = b


lemma rat_mul_assoc (a b c : ℚ) : (a * b) * c = a * (b * c) := by
  ring


lemma rat_mul_right_cancel (a b c : ℚ) (h : a * c = b * c) (hc : c ≠ 0) : a = b := by
  rw [← mul_div_cancel_right a hc, h, mul_div_cancel_right b hc]

-- Show the right-cancellative property holds for ℚ under multiplication.
lemma rat_right_cancellative : right_cancellative ℚ (· * ·) := by
  intro a b c h
  by_cases hc : c = 0
  · have : a * 0 = b * 0 := by rw [hc] at h; exact h
    have : a * 0 = 0 := by rw [mul_zero]
    have : b * 0 = 0 := by rw [mul_zero]
    rw [this] at h
    sorry -- We cannot conclude that a = b if c = 0

  · exact rat_mul_right_cancel a b c h hc

-- Specifically, show that a * 0 = b * 0 does not imply a = b.
example (a b : ℚ) (h : a * 0 = b * 0) : a = b := by
  sorry -- It is not true that a = b.

-- Show that (a * b) * b = a * (b * b) for all a, b ∈ ℚ.
lemma rat_mul_self_assoc (a b : ℚ) : (a * b) * b = a * (b * b) := by
  ring

-- Demonstrate associativity: (a * b) * c = a * (b * c)
lemma rat_mul_assoc' (a b c : ℚ) : (a * b) * c = a * (b * c) := by
  ring
