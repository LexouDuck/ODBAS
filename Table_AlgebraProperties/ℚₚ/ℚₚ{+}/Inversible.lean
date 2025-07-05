import Mathlib.NumberTheory.Padics.PadicNumbers

variable {p : ℕ} [Fact (Nat.Prime p)]

-- Define additive inverse for elements of ℚ_[p]
def IsAddInv (a b : ℚ_[p]) : Prop := a + b = 0 ∧ b + a = 0

theorem exists_add_inv (a : ℚ_[p]) : ∃ b, IsAddInv a b := by
  use -a
  simp [IsAddInv]
  
-- Alternative more explicit proof
theorem exists_add_inv' (a : ℚ_[p]) : ∃ b, a + b = 0 ∧ b + a = 0 := by
  exists -a
  constructor
  · simp
  · simp
