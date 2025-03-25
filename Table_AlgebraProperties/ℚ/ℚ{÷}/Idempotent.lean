import Mathlib.Data.Rat.Basic

 def div (a b : ℚ) : ℚ := a * b⁻¹

 example (a : ℚ) (ha : a ≠ 0) (h : a ≠ 1): div a a ≠ a := by
  unfold div
  have h1 : a * a⁻¹ = 1 := mul_inv_cancel ha
  intro h2
  rw [h1] at h2
  exact h h2
  
 example (a b : ℚ) (ha : a ≠ 0) (hb : b ≠ 0) (h : a ≠ 1): div (div a b) a ≠ div a b := by
   unfold div
   intro h1
   have h2 : (a * b⁻¹) * a⁻¹ = a * b⁻¹ := h1
   have h3 : a * b⁻¹ * a⁻¹ = a * b⁻¹ := by ring_nf at h2; exact h2
   have h4 : b⁻¹ * a⁻¹ = b⁻¹ := by apply mul_left_cancel a h3
   have h5 : a⁻¹ = 1 := by apply mul_right_cancel b⁻¹ h4
   have h6 : a * a = 1 := by
      rw [mul_inv_cancel ha] at h5
      have h6 : a⁻¹ = 1 := inv_eq_one.mpr h5
      exact inv_eq_one.mp h5

   have h7 : a = 1 ∨ a = -1 := by
    have h8 : a * a - 1 = 0 := by
     rw [h6]
     exact sub_self 1

    have h9 : (a - 1) * (a + 1) = 0 := by
      ring_nf
      rw [h8]
    
    cases' eq_zero_or_eq_zero_of_mul_eq_zero h9 with h10 h11

    · left
      apply sub_eq_zero.mp h10

    · right
      have h12 : a = -1 := by
        rw [add_eq_zero_iff_eq_neg] at h11
        assumption
      assumption
   cases' h7 with h7 h8
   · contradiction
   · have h10 : a ≠ -1 := by sorry
     contradiction

 example (a : ℚ) (h : a ≠ 1) (h' : a ≠ 0): a * a ≠ a := by
   intro h1
   have h2 : a * a = a := by assumption
   have h3 : a = 1 ∨ a = 0 := by
    have h4 : a * a - a = 0 := by
     rw [h2]
     exact sub_self a

    have h5 : a * (a - 1) = 0 := by
      ring_nf
      rw [h4]
    cases' eq_zero_or_eq_zero_of_mul_eq_zero h5 with h6 h7
    · left
      exact h6
    · right
      have h8 : a = 1 := by apply sub_eq_zero.mp h7
      assumption
   cases' h3 with h3 h4
   · contradiction
