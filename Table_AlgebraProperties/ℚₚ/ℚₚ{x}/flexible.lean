mport Mathlib.Data.Qadic.Basic

variable (p : ℕ) [Fact (Nat.Prime p)] (x y z w : ℚp p)

def IsFlexible (op : ℚp p → ℚp p → ℚp p) : Prop :=
  ∀ x y : ℚp p, op x (op y x) = op (op x y) x

theorem multiplication_is_flexible : IsFlexible (fun x y => x * y) := by
  unfold IsFlexible
  intro x y
  -- Goal: x * (y * x) = (x * y) * x
  ring 
