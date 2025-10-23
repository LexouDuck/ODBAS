import Mathlib.Data.Set.Basic

 def RightAutodistributive (S : Type) (op : S → S → S) : Prop :=
 ∀ (a b c : S), op a (op b c) = op (op a b) (op a c)

 def sub (x y : Rat) : Rat := x - y

 example : ¬ RightAutodistributive Rat sub := by
   unfold RightAutodistributive
   push_neg -- This replaces `¬ ∀ ...` with `∃ ¬ ...`
   use 1, 2, 3 -- Choose specific rational numbers 1, 2, and 3.  We need to show that 1 - (2 - 3) ≠ (1 - 2) - (1 - 3).
   dsimp [sub] 
   norm_num   
   
   exact Rat.neq_of_num_ne_num (by norm_num)


 def LeftAutodistributive (S : Type) (op : S → S → S) : Prop :=
 ∀ (a b c : S), op (op a b) c = op (op a c) (op b c)
