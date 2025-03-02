 import Mathlib.Data.Set.Basic
 import Mathlib.Data.Real.Basic

 def Medial {S : Type} (op : S → S → S) (a b c d : S) : Prop :=
   op (op a b) (op c d) = op (op a c) (op b d)
 def QMinus (x y : ℝ) : ℝ := x - y
 def MedialProp : Prop :=
   ∀ (a b c d : ℝ), Medial QMinus a b c d

 -- Proof that Q{-} is medial
 theorem medial_qminus : MedialProp := by
   unfold MedialProp
   intro a b c d
   unfold Medial
   unfold QMinus
   -- Now we need to show (a - b) - (c - d) = (a - c) - (b - d)
   ring

 -- Alternatively, a more explicit proof:
 theorem medial_qminus' : MedialProp := by
   unfold MedialProp
   intro a b c d
   unfold Medial
   unfold QMinus
   -- We want to show (a - b) - (c - d) = (a - c) - (b - d)
   -- Start with the left-hand side: (a - b) - (c - d)
   -- (a - b) - (c - d)  = a - b - c + d
   -- Now look at the right-hand side: (a - c) - (b - d)
   -- (a - c) - (b - d)  = a - c - b + d = a - b - c + d
   -- Both sides are equal to a - b - c + d

  

   -- Left-hand side: (a - b) - (c - d)
   have lhs : (a - b) - (c - d) = a - b - c + d := by
     ring

   -- Right-hand side: (a - c) - (b - d)
   have rhs : (a - c) - (b - d) = a - c - b + d := by
     ring

   -- Show that lhs = rhs

   -- Rewrite `a - c - b + d` as `a - b - c + d` because addition and subtraction are commutative.
   --  In general subtraction is not commutative so we will use the ring tactic
   have rhs_eq : a - c - b + d = a - b - c + d := by ring

   -- Now, show that `lhs = rhs`
   rw [lhs, rhs_eq] at rhs
   exact Eq.symm rhs
   -- Alternatively:

   -- Now `lhs` and `rhs` are both equal to `a - b - c + d`, so they are equal to each other.
   -- exact Eq.trans lhs (Eq.symm rhs)  -- The Eq.trans is not needed in this case, since lhs = rhs now by rewriting
  

 #eval medial_qminus
 #eval medial_qminus'

