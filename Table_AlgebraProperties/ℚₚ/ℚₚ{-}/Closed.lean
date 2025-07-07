import Mathlib.NumberTheory.Padics.PadicNumbers
import Mathlib.Data.Set.Basic

variable (p : ℕ) [Fact (Nat.Prime p)] (a b c : ℚ_[p])

example : (a + b) + b = a + (b + b) := by
  simp [add_assoc]

def QpSet : Set (ℚ_[p]) := Set.univ

-- Shows subtraction is closed in ℚ_[p]
theorem qadic_subtraction_closed : ∀ x y ∈ QpSet, x - y ∈ QpSet := by
  simp [QpSet]

-- Alternative formulation using univ directly
theorem qadic_subtraction_closed' : ∀ x y ∈ (⊤ : Set (ℚ_[p])), x - y ∈ (⊤ : Set (ℚ_[p])) := by
  simp

-- Another version showing the result is in ℚ_[p]
theorem qadic_subtraction_closed'' : ∀ (x y : ℚ_[p]), x - y ∈ (⊤ : Set (ℚ_[p])) := by
  intro x y
  exact Set.mem_univ _

-- Closure under left-associated subtraction
theorem qadic_associative_subtraction_closed : 
  ∀ (x y z : ℚ_[p]), (x - y) - z ∈ (⊤ : Set (ℚ_[p])) := by
  intro x y z
  exact Set.mem_univ _

-- Closure under right-associated subtraction  
theorem qadic_associative_subtraction_closed' : 
  ∀ (x y z : ℚ_[p]), x - (y - z) ∈ (⊤ : Set (ℚ_[p])) := by
  intro x y z
  exact Set.mem_univ _
