import Mathlib.Data.Nat.Lcm
import Mathlib.Data.ZMod.Basic

-- Define n as a composite number
def n : ℕ := 6

-- Define the ring ℤ/nℤ
def Z_n := ZMod n

-- Given a non-zero element a
def a : Z_n := 2

-- We need to find z such that lcm(z, a) = z mod n
-- Example in Lean:
example (z : Z_n) (h : (z % a).val = 0) : (z.lcm a) = z :=
begin
  -- Using the fact that lcm(z, a) = z when z is a multiple of a
  exact Nat.lcm_eq_left_iff.mp h,
end
