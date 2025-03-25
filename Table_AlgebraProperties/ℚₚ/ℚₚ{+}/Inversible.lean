import Mathlib.Data.Qadic.Basic

 variable (p : ℕ) [Fact (Nat.Prime p)] (a : ℚp p)

 -- element `a` has an additive inverse `-a` such that `a + (-a) = 0` and `(-a) + a = 0`.
 def IsAddInv (x y : ℚp p) := x + y = 0 ∧ y + x = 0

 theorem has_add_inv : ∀ a : ℚp p, ∃ b : ℚp p, IsAddInv a b := by
  intro a
  use (-a)
  unfold IsAddInv
  simp
 theorem has_add_inv' : ∀ a : ℚp p, ∃ b : ℚp p, IsAddInv a b := by
  intro a
  use (-a)
  unfold IsAddInv
  constructor
  · exact sub_eq_zero.mp (sub_self a)
  · exact sub_eq_zero.mp (sub_self a)


 theorem has_add_inv'' : ∀ a : ℚp p, ∃ b, a + b = 0 ∧ b + a = 0 := by
  intro a
  use -a
  simp
