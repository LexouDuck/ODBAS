import Mathlib.NumberTheory.Padics.PadicNumbers

variable (p : ℕ) [Fact (Nat.Prime p)]

def IsAssociative (op : ℚ_[p] → ℚ_[p] → ℚ_[p]) : Prop :=
  ∀ a b c, op (op a b) c = op a (op b c)

@[instance]
theorem mul_is_associative : IsAssociative (· * ·) :=
  λ a b c => by rw [mul_assoc]
