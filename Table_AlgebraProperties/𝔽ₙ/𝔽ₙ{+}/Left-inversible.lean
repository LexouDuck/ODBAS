import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

-- Define the finite field F_n as the integers modulo n
-- Here, `ZMod n` represents ℤ/nℤ, the integers modulo n
variables (n : ℕ) [Fact (0 < n)]

-- The additive identity in ℤ/nℤ is 0
example (a : ZMod n) : ∃ (a_inv : ZMod n), a + a_inv = 0 :=
begin
  -- The additive inverse of a is -a in ZMod n
  use -a,
  -- Prove that a + (-a) = 0
  exact ZMod.add_neg_self a,
end
