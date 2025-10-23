import Mathlib.NumberTheory.Padics.PadicNumbers

variable (p : ℕ) [Fact (Nat.Prime p)]

-- Definition with explicit p parameter
def IsRightAbsorbentForSubtraction (p : ℕ) [Fact (Nat.Prime p)] (z : ℚ_[p]) : Prop :=
  ∀ a : ℚ_[p], a - z = z

-- Theorem with explicit p parameter
theorem no_right_absorbent_for_subtraction (p : ℕ) [Fact (Nat.Prime p)] : 
  ∀ z : ℚ_[p], ¬ IsRightAbsorbentForSubtraction p z := by
  intro z h  -- Assume z is right-absorbent
  
  -- First test case: a = z
  have h1 : z - z = z := h z
  simp at h1  -- Simplifies to 0 = z
  
  -- Now we know z must be 0
  have z_zero : z = 0 := h1.symm
  
  -- Second test case with z = 0: choose a = 1
  have h2 : (1 : ℚ_[p]) - 0 = 0 := by rw [← z_zero]; exact h 1
  
  -- Simplify to 1 = 0 which is false
  norm_num at h2  -- This gives the contradiction
