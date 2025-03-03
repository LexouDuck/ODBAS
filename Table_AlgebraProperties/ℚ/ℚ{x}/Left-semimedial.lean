import Mathlib.Data.Rat.Basic
import Mathlib.Algebra.Group.Basic

def isLeftAlternative (α : Type) [Mul α] : Prop :=
  ∀ a b : α, a * (a * b) = (a * a) * b

-- Prove that the left alternative property holds for rational numbers with multiplication
theorem Rat.mul_isLeftAlternative : isLeftAlternative ℚ := by
  -- We need to show that for all a, b ∈ ℚ,  a * (a * b) = (a * a) * b
  intro a b
  
  -- Use associativity to rewrite the left-hand side: a * (a * b) = (a * a) * b
  rw [mul_assoc] -- This applies the associativity law to rewrite the expression
  -- Now both sides are equal
  exact rfl  -- rfl (reflexivity) proves that the two sides are equal
