import Mathlib.Algebra.Group.Defs
import Mathlib.Data.Complex.Basic

open Complex

-- Prove that for any complex number `a`, there exists an additive inverse
-- such that `a + (-a) = 0`

example (a : ℂ) : a + (-a) = 0 :=
  add_neg_self a

end
