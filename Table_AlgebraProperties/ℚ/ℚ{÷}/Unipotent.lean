import Mathlib.Data.Rat.Basic

 def div (a b : ℚ) : ℚ := a * b⁻¹
 example (a : ℚ) (ha : a ≠ 1) (ha' : a ≠ -1): a * a ≠ 1 := by
  intro h
  have h1 : a * a = 1 := by assumption
  have h2 : a = 1 ∨ a = -1 := by
    have h3: a * a - 1 = 0 := by
     rw [h1]
     exact sub_self 1

    have h4: (a - 1) * (a + 1) = 0 := by
      ring_nf
      rw [h3]
    
    cases' eq_zero_or_eq_zero_of_mul_eq_zero h4 with h5 h6

    · left
      apply sub_eq_zero.mp h5

    · right
      have h7 : a = -1 := by
        rw [add_eq_zero_iff_eq_neg] at h6
        assumption
      assumption
  cases' h2 with h2 h3
  · contradiction
  · contradiction

 example (a : ℚ) (ha : a ≠ 0): div a a = 1 := by
  unfold div
  rw [mul_inv_cancel ha]
