import Mathlib.Data.Rat.Basic

def rat_div (a b : ℚ) : ℚ := a * (1 / b)

-- Check if division has the left cancellative property, c / a = c / b then a = b. This is equivalent to c * (1/a) = c * (1/b)
example (a b c : ℚ) (hc : c ≠ 0) : rat_div c a = rat_div c b → a = b := by
  intro h
  simp [rat_div] at h
  have ha : a ≠ 0 := by
    intro ha
    simp [ha] at h
    norm_num at h
    exact hc h
  have hb : b ≠ 0 := by
    intro hb
    simp [hb] at h
    norm_num at h
    exact hc h
  rw [mul_eq_mul_left_iff] at h
  cases h with
  | inl h1 =>
    have ha_inv_eq_hb_inv : 1 / a = 1 / b := by
      exact h1
    rw [inv_inj] at ha_inv_eq_hb_inv
    exact ha_inv_eq_hb_inv
  | inr h2 => exfalso; exact hc h2
