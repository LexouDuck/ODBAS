import Mathlib.Algebra.Quaternion

-- Proof that every quaternion has an additive inverse
example (a : Quaternion) : ∃ (a_inv : Quaternion), a + a_inv = 0 :=
begin
  -- The additive inverse of a quaternion `a` is `-a`
  use -a,
  -- Addition of a quaternion and its additive inverse results in 0
  exact Quaternion.add_neg_self a,
end
