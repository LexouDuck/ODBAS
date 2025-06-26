import Mathlib.Data.ZMod.Basic


-- Addition is always cancellative in ℤₚ.
theorem zmod_add_cancellative (p : ℕ) (a b c : ZMod p) (h : a + b = a + c) : b = c := by
  have h' : a + b = a + c := h
  have h'' : -a + (a + b) = -a + (a + c) := by rw [h']
  have h''' : (-a + a) + b = (-a + a) + c := by simp [add_assoc] at h'' ; exact h''
  have h'''' : 0 + b = 0 + c := by simp at h''' ; exact h'''
  simp at h''''
  exact h''''


-- Multiplication is cancellative in ℤₚ *when p is prime and a != 0*.
theorem zmod_mul_cancellative_prime (p : ℕ) [hp : Fact (Nat.Prime p)] (a b c : ZMod p) (ha : a ≠ 0)
  (h : a * b = a * c) : b = c := by
  -- Since p is prime and a ≠ 0, a has a multiplicative inverse.
  have hinv : ∃ ainv : ZMod p, a * ainv = 1 := by
    apply exists_mul_eq_one
    exact ha


  rcases hinv with ⟨ainv, hainv⟩
  have h' : a * b = a * c := h
  have h'' : ainv * (a * b) = ainv * (a * c) := by rw [h']
  have h''' : (ainv * a) * b = (ainv * a) * c := by simp [mul_assoc] at h'' ; exact h''
  have h'''' : 1 * b = 1 * c := by rw [hainv] at h''' ; exact h'''
  simp at h''''
  exact h''''


-- In ZMod p, multiplication is not always cancellative when p is composite.
-- E.g., In ZMod 4, 2 * 1 = 2 * 3, but 1 ≠ 3.
theorem zmod_mul_not_cancellative_composite (p : ℕ) (a b c : ZMod p) (ha : a ≠ 0)
  (h : a * b = a * c) (hbc : ¬(b = c)): False 
