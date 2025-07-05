import Mathlib.NumberTheory.Padics.PadicNumbers

variable (p : ℕ) [Fact (Nat.Prime p)] (a b : ℚ_[p])

def IsCommutative (op : ℚ_[p] → ℚ_[p] → ℚ_[p]) : Prop :=
  ∀ a b : ℚ_[p], op a b = op b a

theorem addition_is_commutative : IsCommutative p (fun x y => x + y) := by
  unfold IsCommutative
  intro a b
  exact add_comm a b  -- or simp [add_comm]

-- The other versions work fine:
theorem addition_is_commutative' : IsCommutative p (fun x y => x + y) := by
  unfold IsCommutative
  intro a b
  apply add_comm

theorem addition_is_commutative'' : IsCommutative p (fun x y => x + y) := by
  unfold IsCommutative
  intro a b
  simp [add_comm]
