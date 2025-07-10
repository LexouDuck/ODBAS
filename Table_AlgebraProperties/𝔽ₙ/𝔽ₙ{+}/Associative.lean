import Mathlib.Algebra.Field.Basic

-- Assume `α` is a type with the field structure
variable {α : Type*} [Field α]

-- Prove the associativity of addition
theorem add_associative (a b c : α) : (a + b) + c = a + (b + c) := by
  -- Use the field axioms to prove this
  exact add_assoc a b c
