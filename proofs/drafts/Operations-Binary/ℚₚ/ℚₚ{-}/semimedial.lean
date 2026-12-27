import Mathlib.NumberTheory.Padics.PadicNumbers

variable (p : ℕ) [Fact (Nat.Prime p)] (x y z w : ℚ_[p])

def IsSemimedial (op : ℚ_[p] → ℚ_[p] → ℚ_[p]) : Prop :=
  ∀ x y z w : ℚ_[p], op (op x y) (op z w) = op (op x z) (op y w)

theorem subtraction_is_semimedial : IsSemimedial p (fun x y : ℚ_[p] => x - y) := by
  unfold IsSemimedial
  intro x y z w
  simp [sub_eq_add_neg]
  ring

example : ¬ (¬ IsSemimedial p (fun x y : ℚ_[p] => x - y)) := by
  intro h
  apply h
  exact subtraction_is_semimedial p
