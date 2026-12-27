import Mathlib.Data.Nat.Lcm

-- Example to show that lcm is commutative
example (a b : ℕ) : lcm a b = lcm b a :=
begin
  exact Nat.lcm_comm a b,
end
