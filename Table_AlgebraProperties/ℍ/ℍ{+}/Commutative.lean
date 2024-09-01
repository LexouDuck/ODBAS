import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Quaternions

-- Define the commutativity proof
lemma quaternion_add_comm (a b : Quaternion) : a + b = b + a :=
begin
  -- Use the commutative property of addition in the real numbers
  exact add_comm a b,
end
