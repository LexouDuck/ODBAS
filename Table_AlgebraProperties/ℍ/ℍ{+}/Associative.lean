import Mathlib.Algebra.Quaternion

theorem quaternion_add_assoc (a b c : Quaternion) : (a + b) + c = a + (b + c) :=
begin
  -- Use the fact that addition on quaternions is associative
  exact add_assoc a b c,
end
