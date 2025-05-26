import Mathlib.Data.Qadic.Basic

variable (p : ℕ) [Fact (Nat.Prime p)] (x y z w : ℚp p)

def IsUnital : Prop :=
  ∃ (e : ℚp p), ∀ (x : ℚp p), x * e = x ∧ e * x = x

theorem multiplication_is_unital : IsUnital := by
  unfold IsUnital
  use 1
  intro x
  constructor
  · -- x * 1 = x
    ring
  · -- 1 * x = x
    ring
