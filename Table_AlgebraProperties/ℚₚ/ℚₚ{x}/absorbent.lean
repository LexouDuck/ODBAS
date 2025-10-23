import Mathlib.NumberTheory.Padics.PadicNumbers

variable (p : ℕ) [Fact (Nat.Prime p)] (x y z w : ℚ_[p])

-- Definition with explicit p parameter
def IsAbsorbent (p : ℕ) [Fact (Nat.Prime p)] (op : ℚ_[p] → ℚ_[p] → ℚ_[p]) (a : ℚ_[p]) : Prop :=
  ∀ x : ℚ_[p], op a x = a ∧ op x a = a

theorem zero_is_absorbent_for_multiplication : IsAbsorbent p (fun x y : ℚ_[p] => x * y) 0 := by
  unfold IsAbsorbent
  intro x
  constructor
  · exact zero_mul x  -- 0 * x = 0
  · exact mul_zero x  -- x * 0 = 0
