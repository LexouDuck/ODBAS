 import Mathlib.Data.Set.Basic
 import Mathlib.Data.Set.Function
 import Mathlib.Logic.Equiv.Basic

 /-
  Let's formalize the statement:
  "∀(S in Set), ∀(a,b,c,d ∈ S), ∀(○ ∈ S×S→S) :  Q{-} is left alternative"

  where Q{-} is a quasi-group with subtraction.

  Left Alternative Law: a ○ (a ○ b) = (a ○ a) ○ b

  We want to show this in Lean 4.
 -/

 universe u

 variable (S : Type u) (op : S → S → S)

 -- Define the left alternative property
 def LeftAlternative : Prop :=
   ∀ (a b : S), op a (op a b) = op (op a a) b

 -- Example structure with a subtraction-like operation
 structure QuasiGroupSub (S : Type u) where
   sub : S → S → S -- represents the operation

 -- Example of a concrete quasi-group with subtraction on the set S.
 -- Let's define the property of the quasi-group with subtraction being left alternative.
 def QuasiGroupSubLeftAlternative (qg : QuasiGroupSub S) : Prop :=
   ∀ (a b : S), qg.sub a (qg.sub a b) = qg.sub (qg.sub a a) b

 variable (qg : QuasiGroupSub S)
 example (h : QuasiGroupSubLeftAlternative qg) (a b : S) : qg.sub a (qg.sub a b) = qg.sub (qg.sub a a) b := by
   apply h

 /-
 To show that the statement "∀(S in Set), ∀(a,b,c,d ∈ S), ∀(○ ∈ S×S→S) :  Q{-} is left alternative"
 does *not* hold, we need a counterexample.  We need a specific quasi-group with subtraction that *fails*
 the left alternative property.

 Consider integers with subtraction. This is not left alternative.
 a = 1
 b = 2
 a - (a - b) = 1 - (1 - 2) = 1 - (-1) = 2
 (a - a) - b = (1 - 1) - 2 = 0 - 2 = -2
 2 != -2
 -/


 def Ints : Type := Int

 def intSub : Ints → Ints → Ints := fun x y => x - y -- Standard integer subtraction

 instance : Sub Int where
   sub := intSub

 def IntQuasiGroup : QuasiGroupSub Ints := {sub := intSub}

 -- Prove that subtraction on integers is *not* left alternative.
 example : ¬QuasiGroupSubLeftAlternative IntQuasiGroup := by
   unfold QuasiGroupSubLeftAlternative
   push_neg
   use 1, 2
   simp
   norm_num
