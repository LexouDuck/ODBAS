import Mathlib.Data.Qadic.Basic

 variable (p : ℕ) [Fact (Nat.Prime p)] (a b : ℚp p)

 def IsCommutative (op : ℚp p → ℚp p → ℚp p) : Prop :=
  ∀ a b : ℚp p, op a b = op b a

 theorem addition_is_commutative : IsCommutative (fun x y => x + y) := by
  unfold IsCommutative
  intro a b
  simp [add_comm]  -- Directly uses the commutativity of addition
 theorem addition_is_commutative' : IsCommutative (fun x y => x + y) := by
  unfold IsCommutative
  intro a b
  apply add_comm

 theorem addition_is_commutative'' : IsCommutative (fun x y => x + y) := by
  unfold IsCommutative
  intro a b
  refl
