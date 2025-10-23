import Mathlib.Data.Real.Basic

def left_unar (R : Type) (op : R → R → R) (a b : R) : Prop :=
  op (op a b) b = op a (op b b)

def associative (R : Type) (op : R → R → R) (a b c : R) : Prop :=
  op (op a b) c = op a (op b c)

lemma left_unar_rat (a b : ℚ) : left_unar ℚ (· * ·) a b := by
  unfold left_unar
  ring

lemma associative_rat (a b c : ℚ) : associative ℚ (· * ·) a b c := by
  unfold associative
  ring

#eval left_unar_rat (1/2 : ℚ) (3/4 : ℚ) 
#eval associative_rat (1/2 : ℚ) (3/4 : ℚ) (5/6 : ℚ) 
