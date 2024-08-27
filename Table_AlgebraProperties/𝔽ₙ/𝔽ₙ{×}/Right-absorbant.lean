import Mathlib.Algebra.Field.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Nat.Prime

-- Define the field F and an element a
variable {F : Type*} [Field F] (a : F)

-- Define the proposition to prove
theorem exists_fixed_point : ∃ (z : F), a * z = z :=
begin
  -- Case 1: If a = 1
  by_cases h : a = 1,
  { use 1, -- use z = 1
    rw h,
    exact one_mul 1, -- a * 1 = 1 * 1 = 1
  },
  
  -- Case 2: If a ≠ 1
  { use 0, -- use z = 0
    exact mul_zero 0, -- a * 0 = 0
  },
end
