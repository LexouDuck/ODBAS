import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.Group.Defs

-- Assume we are working with a finite field
variables {F : Type*} [Field F]

-- Define the subtraction operation
def sub_op (a b : F) : F := a - b

-- Check the property: a ∘ b = b⁻¹ ∘ a
-- where ∘ denotes subtraction
theorem sub_property (a b : F) : sub_op a b = sub_op (b⁻¹) a ↔ a - b = -b - a := by
  -- by definition of subtraction
  unfold sub_op
  -- simplify the right-hand side
  split
  · intro h
    rw [sub_op, sub_op]
    -- unfold definition to solve the equality
    exact h
  · intro h
    rw [sub_op, sub_op]
    -- unfold definition to solve the equality
    exact h

-- Test the theorem with specific values if necessary
example (a b : F) : sub_op a b = sub_op (b⁻¹) a ↔ a - b = -b - a :=
sub_property a b

end
