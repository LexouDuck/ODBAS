import Mathlib.Data.Qadic.Basic

 variable (p : ℕ) [Fact (Nat.Prime p)] (a b : ℚp p)

 def IsCommutative (op : ℚp p → ℚp p → ℚp p) : Prop :=
  ∀ a b : ℚp p, op a b = op b a


 theorem subtraction_is_commutative : IsCommutative (fun x y => x - y) := by
  unfold IsCommutative
  intro a b
  -- Show a - b = b - a  for all a and b in ℚp p

 def IsNotCommutative (op : ℚp p → ℚp p → ℚp p) : Prop :=
  ¬ ∀ a b : ℚp p, op a b = op b a


 theorem subtraction_is_not_commutative : IsNotCommutative (fun x y => x - y) := by
  unfold IsNotCommutative
  intro h
  --h is the assumption that ∀ a b : ℚp p, a - b = b - a
  --To prove this isn't the case, we need to find a counter example
  --Assume a = 1 and b = 2
  let a := (1 : ℚp p)
  let b := (2 : ℚp p)
  --from the assumption that it is commutative, a - b = b - a
  --have the proof to show (1 - 2 = 2 - 1) is false, or -1 = 1

  --Use this to construct a contradiction.
  have contra : a - b ≠ b - a := by
    simp
    norm_cast
    norm_num

  exact contra
