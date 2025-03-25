import Mathlib.Data.Rat.Basic


def rat_div (a b : ℚ) : ℚ := a * (1 / b)

-- Check if division has the (right) cancellative property, a / c = b / c then a = b. This is equivalent to a * (1/c) = b * (1/c)
example (a b c : ℚ) (hc : c ≠ 0) : rat_div a c = rat_div b c → a = b := by
  intro h
  simp [rat_div] at h
  have h' : (1 / c) ≠ 0 := by
    intro h''
    rw [inv_eq_zero] at h''
    apply hc
    exact h''
  rw [mul_eq_mul_right_iff] at h
  cases h with
  | inl h1 => exact h1
  | inr h2 => exfalso; apply h'; exact h2
