import data.nat.lcm
import data.nat.gcd

-- Define the LCM operation
open Nat

-- Prove the associativity of LCM
theorem lcm_assoc (a b c : ℕ) : lcm (lcm a b) c = lcm a (lcm b c) :=
begin
  -- The associativity of LCM is already proven in Lean's library
  exact Nat.lcm_assoc a b c,
end
