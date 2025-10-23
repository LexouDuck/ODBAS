import data.nat.lcm
import data.nat.gcd

-- Define the LCM operation
def lcm (a b : ℕ) : ℕ := Nat.lcm a b

-- Prove the distributive property
theorem lcm_distributive (a b c : ℕ) : 
  lcm a (lcm b c) = lcm (lcm a b) (lcm a c) :=
begin
  -- Use the distributive property of LCM
  exact Nat.lcm_distrib_left a b c,
end
