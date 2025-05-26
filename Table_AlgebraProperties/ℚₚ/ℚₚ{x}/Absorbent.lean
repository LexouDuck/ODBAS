import Mathlib.Data.Qadic.Basic

variable (p : ℕ) [Fact (Nat.Prime p)] (x y z w : ℚp p)

-- Property: a is absorbent for op
def IsAbsorbent (op : ℚp p → ℚp p → ℚp p) (a : ℚp p) : Prop :=
  ∀ x : ℚp p, op a x = a ∧ op x a = a

theorem zero_is_absorbent_for_multiplication : IsAbsorbent (fun x y => x * y) 0 := by
  unfold IsAbsorbent
  intro x
  constructor
  · -- 0 * x = 0
    show (0 : ℚp p) * x = 0
    ring
  · -- x * 0 = 0
    show x * (0 : ℚp p) = 0
    ring
