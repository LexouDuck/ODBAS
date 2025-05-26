import Mathlib.Data.Qadic.Basic

variable (p : ℕ) [Fact (Nat.Prime p)] (x y z w : ℚp p)

def IsCommutative (op : ℚp p → ℚp p → ℚp p) : Prop :=
  ∀ x y : ℚp p, op x y = op y x

theorem multiplication_is_commutative : IsCommutative (fun x y => x * y) := by
  unfold IsCommutative
  intro x y
  show x * y = y * x
  ring
