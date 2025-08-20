import Mathlib.Tactic

/--
We define a toy structure `FnSqrt` that represents a set `α`
with a binary operation `sqrtOp`.
-/
structure FnSqrt (α : Type _) where
  sqrtOp : α → α → α

/--
The left-unital property states that there exists an element `e : α`
such that `sqrtOp e a = a` for all `a`.
-/
class LeftUnital (α : Type _) (S : FnSqrt α) where
  e : α
  left_unit : ∀ a : α, S.sqrtOp e a = a

/--
Example instance:  
On natural numbers, define `sqrtOp e a := a`.  
Then `0` is a left-unit.
-/
def trivialSqrt : FnSqrt ℕ :=
  { sqrtOp := fun _ a => a }

instance : LeftUnital ℕ trivialSqrt where
  e := 0
  left_unit := by
    intro a
    simp [trivialSqrt]

/--
Theorem: In any `FnSqrt α` that has a left-unit,  
the chosen `e` satisfies `sqrtOp e a = a`.
-/
theorem leftUnitHolds {α : Type _} {S : FnSqrt α} [h : LeftUnital α S] :
    ∀ a : α, S.sqrtOp h.e a = a :=
  h.left_unit
