import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.GroupPower.Basic

variable {F : Type*} [Field F] {a b : F}

-- Define the proposition we want to show
def my_proposition (a b : F) : Prop := a + b = (-b) + a

-- Show that this proposition is true in fields of characteristic not 2
theorem add_not_inverse (a b : F) : a + b = (-b) + a := by
  -- In a field, addition is commutative
  exact add_comm a b
