import Mathlib.Data.Nat.Lcm

-- Prove that lcm (lcm b a) a = lcm b (lcm a a)
theorem lcm_lcm_eq_lcm_lcm (b a : ℕ) : 
  lcm (lcm b a) a = lcm b (lcm a a) :=
begin
  -- Use the definition of lcm and its properties
  rw [lcm_comm, lcm_assoc],
end
