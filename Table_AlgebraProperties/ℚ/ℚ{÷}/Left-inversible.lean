import Mathlib.Data.Rat.Basic

 -- Define division for rationals
 def div (a b : ℚ) : ℚ := a * b⁻¹

 -- Check the left inversive property (a / b) / b = a / (b / b)
 example (a b : ℚ) (hb : b ≠ 0): div (div a b) b = a * b⁻¹ * b⁻¹ := by
   unfold div
   simp
   ring

 -- Check the left inversive property (a / b) / c = a / (b / c)
 example (a b c : ℚ) (hb : b ≠ 0) (hc : c ≠ 0) (h : c ≠ 1) (h' : c ≠ -1) : div (div a b) c ≠ div a (div b c) := by
   unfold div
   have h1 : (a * b⁻¹) * c⁻¹ = a * (b⁻¹ * c⁻¹) := by ring
   have h2 : a * (b * c⁻¹)⁻¹ = a * (c * b⁻¹) := by
     simp
     ring
   intro h3
   have h4 : a * (b⁻¹ * c⁻¹) = a * (b⁻¹ * c) := by
    rw [h3]
    apply h2

   have h5 : b⁻¹ * c⁻¹ = b⁻¹ * c := by
    apply mul_left_cancel a h4

   have h6 : c⁻¹ = c := by
    apply mul_left_cancel b⁻¹ h5
   
   have h7: c * c = 1 := by
    rw [h6]
    exact inv_mul_cancel hc
   
   have h8: c = 1 ∨ c = -1 := by
    have h9: c * c - 1 = 0 := by
     rw [h7]
     exact sub_self 1
    
    have h10: (c - 1) * (c + 1) = 0 := by
      ring_nf
      rw [h9]
    
    cases' eq_zero_or_eq_zero_of_mul_eq_zero h10 with h11 h12

    · left
      apply sub_eq_zero.mp h11

    · right
      have h13 : c = -1 := by
        rw [add_eq_zero_iff_eq_neg] at h12
        assumption
      assumption
   cases' h8 with h8 h9
   · contradiction
   · contradiction
