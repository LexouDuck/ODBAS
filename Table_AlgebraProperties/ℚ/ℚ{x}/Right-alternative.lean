import Mathlib.Data.Rat.Basic
import Mathlib.Algebra.Group.Basic

def right_alternative (op : Rat → Rat → Rat) (a b : Rat) : Prop :=
  op (op a b) b = op a (op b b)

def associative (op : Rat → Rat → Rat) (a b c : Rat) : Prop :=
  op (op a b) c = op a (op b c)

theorem rat_mul_right_alternative (a b : Rat) : right_alternative (· * ·) a b := by
  unfold right_alternative
  rw [mul_assoc] --  (a * b) * b = a * (b * b)

theorem rat_mul_associative (a b c : Rat) : associative (· * ·) a b c := by
  unfold associative
  rw [mul_assoc] --(a * b) * c = a * (b * c)

#eval rat_mul_right_alternative (3/4) (1/2)
#eval rat_mul_associative (3/4) (1/2) (1/3)
