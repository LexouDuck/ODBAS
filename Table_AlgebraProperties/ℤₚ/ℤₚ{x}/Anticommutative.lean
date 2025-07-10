import Mathlib.Data.ZMod.Basic

theorem zmod_add_not_anticomm (p : ℕ) (a b : ZMod p) : 
    ¬(a + b = -(b + a)) ∨ (2 : ZMod p) = 0 := by
  by_cases h2 : (2 : ZMod p) = 0
  · right; exact h2
  · left
    intro contra
    have h' : a + b = -(b + a) := contra
    have h'' : a + b = -b - a := by rw [h']; simp only [neg_add]
    have h''' : a + b = -a - b := by rw [add_comm b a] at h'; simp only [h', neg_add]
    have h'''' : a + b + a + b = 0 := by
      rw [h''', ← add_assoc, ← add_assoc, h'']
      simp only [add_left_neg]
    have h''''' : (2 : ZMod p) * (a + b) = 0 := by
      rw [← two_mul, ← add_assoc, add_self_eq_zero] at h''''
      exact h''''
    apply h2
    rw [← mul_eq_zero] at h'''''
    exact h'''''.resolve_right (λ h ↦ by
      rw [h, neg_zero] at contra
      simp only [add_zero] at contra
      rw [contra, add_comm, contra] at h''''
      simp only [add_zero] at h'''')

theorem zmod_mul_not_anticomm (p : ℕ) (a b : ZMod p) :
    ¬(a * b = -(b * a)) ∨ (2 : ZMod p) = 0 := by
  by_cases h2 : (2 : ZMod p) = 0
  · right; exact h2
  · left
    intro contra
    have h' : a * b = -(b * a) := contra
    have h'' : a * b + b * a = 0 := by rw [h']; simp only [add_left_neg]
    have h''' : a * b = -a * b := by rw [mul_comm b a] at h'; exact h'
    have h'''' : a * b + a * b = 0 := by rw [← h''', h'']
    have h''''' : (2 : ZMod p) * (a * b) = 0 := by
      rw [← two_mul, h'''']
    apply h2
    rw [← mul_eq_zero] at h'''''
    exact h'''''.resolve_right (λ h ↦ by
      rw [h, neg_zero] at contra
      simp only [mul_zero] at contra
      rw [contra, mul_comm, contra] at h''''
      simp only [mul_zero] at h'''')
