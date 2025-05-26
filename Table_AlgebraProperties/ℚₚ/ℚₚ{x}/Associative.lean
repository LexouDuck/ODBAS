import Mathlib.Data.Qadic.Basic

variable (p : ℕ) [Fact (Nat.Prime p)] (x y z w : ℚp p)

def IsAssociative : Prop :=
  ∀ a b c : ℚp p, (a * b) * c = a * (b * c)

theorem Mul_is_Associative : IsAssociative := by
  unfold IsAssociative
  intro a b c
  ring
