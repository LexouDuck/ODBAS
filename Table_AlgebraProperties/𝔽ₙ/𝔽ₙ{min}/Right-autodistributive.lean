import Mathlib.Data.Real.Basic

-- Prove the statement for real numbers
example (a b c : ℝ) : min (min b c) a = min (min b a) (min c a) :=
begin
  -- Use the property that `min` is associative and commutative
  exact min_assoc _ _ _,
end
