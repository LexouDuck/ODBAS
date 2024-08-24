import Mathlib.Data.Finset.Basic
import Mathlib.Data.Nat.Basic
import Mathlib.Algebra.Field.Basic

-- Assume `b` and `a` are elements of a finite field `F`, and `F` is a field
variables {F : Type} [Field F] (b a : F)

-- The statement we want to check
example : b - (a - a) = b := by
  -- Simplify the inner subtraction
  simp [sub_self] -- `a - a = 0` for any `a` in a field

  -- Now simplify the outer subtraction
  simp [sub_zero] -- `b - 0 = b`

end
