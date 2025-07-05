import Mathlib

variable (p : ℕ) [Fact (Nat.Prime p)] (a b c : ℚ_[p])

example : (a + b) + b = a + (b + b) := by
  simp [add_assoc]

-- The closed property holds for a, b, c ∈ ℚₚ with addition as the operation.
def QpSet (p : ℕ) [Fact (Nat.Prime p)] : Set (ℚ_[p]) := Set.univ

theorem qadic_addition_closed : ∀ (x y : ℚ_[p]), x + y ∈ QpSet p := by
  unfold QpSet
  simp
  -- Goal is: ∀ (x y : ℚ_[p]), True
  intro x y
  trivial

-- Alternative: Direct proof that addition is closed in the type
theorem qadic_addition_closed' : ∀ (x y : ℚ_[p]), x + y ∈ (Set.univ : Set (ℚ_[p])) := by
  intro x y
  simp

-- Since ℚ_[p] is a type, every element belongs to it by definition
theorem qadic_addition_type_closed : ∀ (x y : ℚ_[p]), ∃ z : ℚ_[p], z = x + y := by
  intro x y
  use x + y
  rfl

theorem qadic_associative_addition_closed : ∀ (x y z : ℚ_[p]), (x + y) + z ∈ (Set.univ : Set (ℚ_[p])) := by
  intro x y z
  simp

theorem qadic_associative_addition_closed' : ∀ (x y z : ℚ_[p]), x + (y + z) ∈ (Set.univ : Set (ℚ_[p])) := by
  intro x y z
  simp
