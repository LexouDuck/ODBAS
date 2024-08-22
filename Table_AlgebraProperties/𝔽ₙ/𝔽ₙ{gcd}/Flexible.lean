import data.gcd.basic

-- Define a, b as natural numbers
variables (a b : ℕ)

-- Prove the equality
example : gcd (gcd a b) a = gcd a (gcd b a) :=
begin
  -- Use the associativity and commutativity properties of gcd
  exact gcd_assoc a b a,
end
