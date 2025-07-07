import Mathlib.NumberTheory.Padics.PadicNumbers
import Mathlib.Tactic

variable {p : ℕ} [Fact (Nat.Prime p)] (a b : ℚ_[p])

/-- Define the property of being an absorbent element for subtraction -/
def IsAbsorbentForSubtraction (z : ℚ_[p]) : Prop :=
  ∀ a : ℚ_[p], a - z = z

theorem zero_is_not_absorbent_for_subtraction : ¬ IsAbsorbentForSubtraction (0 : ℚ_[p]) := by
  unfold IsAbsorbentForSubtraction
  intro h  -- Assume 0 IS absorbent for subtraction: a - 0 = 0 for all a
  
  -- Choose a specific value for a: let a = 1
  let a : ℚ_[p] := 1
  
  -- Apply the absorbent property assumption: a - 0 = 0
  have h1 : a - 0 = 0 := h a
  
  -- Simplify using our specific value: 1 - 0 = 0
  have h2 : (1 : ℚ_[p]) - 0 = 0 := by
    unfold a at h1
    exact h1
  
  -- Simplify further: 1 = 0
  have h3 : (1 : ℚ_[p]) = 0 := by
    simp only [sub_zero] at h2
    exact h2
  
  -- We know that 1 ≠ 0
  have h4 : (1 : ℚ_[p]) ≠ 0 := by
    norm_num
  
  exact h4 h3
