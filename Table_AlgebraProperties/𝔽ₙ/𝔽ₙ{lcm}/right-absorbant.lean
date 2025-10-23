import Mathlib.Data.Nat.Lcm
import Mathlib.Data.Nat.Gcd
import Mathlib.Data.ZMod.Basic

-- Define n as a natural number
def n : ℕ := 6 -- Example value for n; can be any natural number

-- Define Zmod_n as ZMod n
def Zmod_n := ZMod n

-- Example to show there exists a z in Zmod_n such that lcm(a, z) = z
example (a : Zmod_n) : ∃ (z : Zmod_n), Nat.lcm a.val z.val = z.val :=
begin
  -- Choose z = 0
  use 0,
  -- Verify that lcm(a, 0) = 0
  exact Nat.lcm_zero_right a.val,
end
