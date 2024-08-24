import data.nat.lcm

-- We are working with natural numbers and lcm
open nat

-- The lemma to prove
lemma lcm_associative (a b : ℕ) : lcm (lcm a b) a = lcm a (lcm b a) :=
begin
  -- Use the associative property of lcm
  exact lcm_assoc a b a,
end
