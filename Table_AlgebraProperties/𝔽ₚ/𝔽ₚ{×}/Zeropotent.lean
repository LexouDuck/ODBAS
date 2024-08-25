import Mathlib.Algebra.Field

-- Assume we are working in a field (which includes finite fields as a special case)
variables {F : Type*} [Field F] -- General field F

-- Define variables a and b in the field
variables (a b : F)

-- State and prove the equality (a * a) * b = b * (a * a)
example : (a * a) * b = b * (a * a) :=
begin
  -- Use the commutative property of multiplication
  exact mul_comm (a * a) b,
end
