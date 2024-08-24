import Mathlib.Data.Nat.Lcm

open Nat

-- Example showing when the equality holds
example (a b : ℕ) (h : a % b = 0) : lcm b (lcm a a) = lcm a a :=
begin
  -- Use the fact that lcm(a, a) = a
  have : lcm a a = a,
  { simp only [lcm_self_left] },
  
  -- Use the condition that a is divisible by b
  rw this,
  simp only [lcm, Nat.lcm_dvd_right, dvd_of_mod_eq_zero h],
end
