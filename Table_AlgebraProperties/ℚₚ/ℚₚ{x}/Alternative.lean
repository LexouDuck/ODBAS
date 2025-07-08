import Mathlib.NumberTheory.Padics.PadicNumbers

variable (p : ℕ) [Fact (Nat.Prime p)] (x y z w : ℚ_[p])

def IsAlternative (p : ℕ) [Fact (Nat.Prime p)] (op : ℚ_[p] → ℚ_[p] → ℚ_[p]) : Prop :=
  ∀ x y : ℚ_[p],
  op x (op x y) = op (op x x) y ∧
  op (op x y) x = op x (op y x) ∧
  op y (op x x) = op (op y x) x

theorem multiplication_is_alternative : IsAlternative p (fun x y : ℚ_[p] => x * y) := by
  unfold IsAlternative
  intro x y
  constructor
  · -- x * (x * y) = (x * x) * y
    exact (mul_assoc x x y).symm
  constructor
  · -- (x * y) * x = x * (y * x)
    rw [mul_comm y x, mul_assoc]
  · -- y * (x * x) = (y * x) * x
    exact (mul_assoc y x x).symm

def WeakAssociativity (p : ℕ) [Fact (Nat.Prime p)] (op : ℚ_[p] → ℚ_[p] → ℚ_[p]) : Prop :=
  ∀ x y z : ℚ_[p], (op x y = op y x) → (op (op x y) z = op x (op y z))

theorem multiplication_is_weakly_associative : WeakAssociativity p (fun x y : ℚ_[p] => x * y) := by
  unfold WeakAssociativity
  intro x y z hxy
  simp only at hxy ⊢
  rw [hxy, mul_assoc]

def LeftDistributivity (p : ℕ) [Fact (Nat.Prime p)] (op op2 : ℚ_[p] → ℚ_[p] → ℚ_[p]) : Prop :=
  ∀ x y z : ℚ_[p], op x (op2 y z) = op2 (op x y) (op x z)

theorem multiplication_is_left_distributive_over_addition : 
  LeftDistributivity p (fun x y : ℚ_[p] => x * y) (fun x y : ℚ_[p] => x + y) := by
  unfold LeftDistributivity
  exact left_distrib

def RightDistributivity (p : ℕ) [Fact (Nat.Prime p)] (op op2 : ℚ_[p] → ℚ_[p] → ℚ_[p]) : Prop :=
  ∀ x y z : ℚ_[p], op (op2 x y) z = op2 (op x z) (op y z)

theorem multiplication_is_right_distributive_over_addition : 
  RightDistributivity p (fun x y : ℚ_[p] => x * y) (fun x y : ℚ_[p] => x + y) := by
  unfold RightDistributivity
  exact right_distrib
