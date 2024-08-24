import data.nat.lcm -- Import the lcm definitions and properties

-- Prove that (lcm b a) lcm a = lcm b (lcm a a)
theorem lcm_lcm_eq_lcm_lcm (b a : ℕ) : 
  (lcm b a) = lcm b (lcm a a) :=
begin
  -- Use the definition of lcm and its properties
  rw [lcm_assoc, lcm_comm],
  -- Note: The `lcm_comm` theorem asserts that lcm is commutative, so it can be used to reorder terms.
  -- `lcm_assoc` is the associativity property of lcm.
  exact lcm_assoc b a a,
end
