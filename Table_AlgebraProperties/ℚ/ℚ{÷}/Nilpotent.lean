import Mathlib.Data.Rat.Basic

 def div (a b : ℚ) : ℚ := a * b⁻¹

 example (a : ℚ) (ha : a ≠ 0): a * a ≠ 0 := by
  intro h
  have h1 : a * a = 0 := by assumption
  apply mul_eq_zero.mp h1
  left
  assumption

 
 example (a : ℚ) (ha : a ≠ 0): div a a ≠ 0 := by
  unfold div
  intro h
  have h1 : a * a⁻¹ = 0 := by assumption
  rw [mul_inv_cancel ha] at h1
  exact zero_ne_one h1

  example (a b : ℚ) (ha : a ≠ 0) (hb : b ≠ 0): div (div a b) (div a b) ≠ 0 := by
  unfold div
  intro h1
  have h2 : (a * b⁻¹) * (a * b⁻¹)⁻¹ = 0 := by assumption
  have h3 : (a * b⁻¹) * (b * a⁻¹) = 0 := by simp at h2; exact h2
  have h4 : 1 = 0 := by
    have h5 : a * b⁻¹ ≠ 0 := by  
      have h7 : a * b⁻¹ = 0 := by assumption
      have h8 : a = 0 := by     
        apply mul_eq_zero.mp h7
        left
        assumption
      exact ha h8                 
    rw [mul_inv_cancel h5] at h3  
    exact h3                     
  exact zero_ne_one h4       
