import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.GroupPower.Basic

variable {F : Type*} [Field F] {a b : F}

-- The correct statement showing commutativity in any field
theorem add_comm_in_field (a b : F) : a + b = b + a := 
  add_comm a b

-- A more interesting property involving negation
theorem neg_add_comm (a b : F) : a + b = (-b) + a ↔ b = -b := by
  constructor
  · intro h
    rw [← add_left_inj a, add_comm a b, h, add_comm (-b) a, add_assoc, 
        add_left_neg, zero_add, add_comm]
  · intro h
    rw [h, add_comm (-b) a]
