import Mathlib.Data.Rat.Basic

 def div (a b : ℚ) : ℚ := a * b⁻¹

 example (a b : ℚ) (hb : b ≠ 0): div (a) (div b b) = a := by
   unfold div
   simp
   rw [mul_inv_cancel hb]
   simp

 example (a b : ℚ) (hb : b ≠ 0): div (div a b) b = div a (div b b) := by
   unfold div
   simp
   rw [mul_inv_cancel hb]
   ring

 example (a b c : ℚ) (hb : b ≠ 0) (hc : c ≠ 0) (h : c ≠ 1) (h' : c ≠ -1) : div (div a b) c ≠ div a (div b c) := by
  unfold div
  have h1 : (a * b⁻¹) * c⁻¹ = a * (b⁻¹ * c⁻¹) := by ring
  have h2 : a * (b * c⁻¹)⁻¹ = a * (c * b⁻¹) := by
    simp
    ring
  intro h3
  have h4 : a * (b⁻¹ * c⁻¹) = a * (c * b⁻¹) := by
   rw [h3]

  have h5 : b⁻¹ * c⁻¹ = c * b⁻¹ := by
    apply mul_left_cancel a h4

  have h6 : b⁻¹ * c⁻¹ = b⁻¹ * c := by
   rw [mul_comm b⁻¹ c] at h5
   exact h5

  have h7 : c⁻¹ = c := by
   apply mul_left_cancel b⁻¹ h6
   

  have h8: c * c = 1 := by
   rw [h7]
   exact inv_mul_cancel hc

  have h9: c = 1 ∨ c = -1 := by
   have h10: c * c - 1 = 0 := by
    rw [h8]
    exact sub_self 1

   have h11: (c - 1) * (c + 1) = 0 := by
     ring_nf
     rw [h10]

   cases' eq_zero_or_eq_zero_of_mul_eq_zero h11 with h12 h13

   · left
     apply sub_eq_zero.mp h12

   · right
     have h14 : c = -1 := by
       rw [add_eq_zero_iff_eq_neg] at h13
       assumption
     assumption
  cases' h9 with h10 h11
  · contradiction
  · contradiction
