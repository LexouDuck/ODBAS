import Mathlib.Data.Qadic.Basic

variable (p : ℕ) [Fact (Nat.Prime p)] (x y z w : ℚp p)

def IsAlternative (op : ℚp p → ℚp p → ℚp p) : Prop :=
  ∀ x y : ℚp p,
  op x (op x y) = op (op x x) y ∧
  op (op x y) x = op x (op y x) ∧
  op y (op x x) = op (op y x) x

theorem multiplication_is_alternative : IsAlternative (fun x y => x * y) := by
  unfold IsAlternative
  intro x y
  constructor
  · -- x * (x * y) = (x * x) * y
    show x * (x * y) = (x * x) * y
    ring -- Uses the associativity of multiplication.
  · -- (x * y) * x = x * (y * x)
    show (x * y) * x = x * (y * x)
    ring -- Uses associativity and commutativity.
  · -- y * (x * x) = (y * x) * x
    show y * (x * x) = (y * x) * x
    ring -- Uses associativity.

-- Weak Associativity
def WeakAssociativity (op : ℚp p → ℚp p → ℚp p) : Prop :=
  ∀ x y z : ℚp p, (op x y = op y x) → (op (op x y) z = op x (op y z))

theorem multiplication_is_weakly_associative : WeakAssociativity (fun x y => x * y) := by
  unfold WeakAssociativity
  intro x y z hxy
  ring

-- Left Distributivity over Addition
def LeftDistributivity (op : ℚp p → ℚp p → ℚp p) (op2 : ℚp p → ℚp p → ℚp p): Prop :=
  ∀ x y z : ℚp p, op x (op2 y z) = op2 (op x y) (op x z)

theorem multiplication_is_left_distributive_over_addition : LeftDistributivity (fun x y => x * y) (fun x y => x + y) := by
  unfold LeftDistributivity
  intro x y z
  ring

-- Right Distributivity over Addition
def RightDistributivity (op : ℚp p → ℚp p → ℚp p) (op2 : ℚp p → ℚp p → ℚp p): Prop :=
  ∀ x y z : ℚp p, op (op2 x y) z = op2 (op x z) (op y z)

theorem multiplication_is_right_distributive_over_addition : RightDistributivity (fun x y => x * y) (fun x y => x + y) := by
  unfold RightDistributivity
  intro x y z
  ring
