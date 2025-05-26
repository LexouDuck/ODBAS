 import Mathlib.Data.Rat.Basic
 import Mathlib.Data.Rat.Order
 import Mathlib.FieldTheory.Localization
 import Mathlib.Tactic

 def Qp := Rat

 namespace Qp
 def div (a b : Qp) : Qp := a / b

 instance : Div Qp where
   div := div
 example : ¬ ∀ (a b c : Qp), (a / b) / c = a / (b / c) := by
   push_neg
   use 1, 2, 3
   norm_num
   apply Rat.neq_of_num_neq_num
   simp


 example : ¬ ∀ (a b c : Qp), (a / b) / c = a / (b / c) := by
   push_neg
   use 1, 2, 3
   norm_num
   apply Rat.neq_of_num_neq_num
   simp

 end Qp
