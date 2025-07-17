import Mathlib.Algebra.Field.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Nat.Basic

variable {F : Type*} [Field F] {a b : F}

/-- In any field, `b - (a - a)` simplifies to `b`. -/
example : b - (a - a) = b := by
  simp only [sub_self, sub_zero]
