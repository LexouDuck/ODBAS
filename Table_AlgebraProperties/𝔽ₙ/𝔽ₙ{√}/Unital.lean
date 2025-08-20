import Mathlib.Algebra.Group.Defs

structure FnSqrt (α : Type) where
  carrier : α

namespace FnSqrt

variable {α : Type} [Inhabited α]

class SqrtOp (α : Type) where
  sqrtOp : α → α → α

infixl:70 " ∘√ " => SqrtOp.sqrtOp

-- Define unital property for the sqrt operation
def unital (e : α) [SqrtOp α] : Prop :=
  ∀ a : α, (e ∘√ a) = a ∧ (a ∘√ e) = a

-- Example instance: take α = Nat, sqrtOp := (fun _ b => b)
-- This makes the "left unit" just act as identity
instance : SqrtOp Nat where
  sqrtOp := fun _ b => b

-- Now prove unital with 0 as the left unit
theorem sqrt_unital_nat : unital (0 : Nat) := by
  intro a
  constructor
  · -- left unit
    simp [SqrtOp.sqrtOp]
  · -- right unit
    simp [SqrtOp.sqrtOp]

end FnSqrt
