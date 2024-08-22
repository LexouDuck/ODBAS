import data.gcd -- Import gcd properties

-- Define integers a, b, c
variables (a b c : ℕ)

-- Prove that gcd operation is associative
example : gcd a (gcd b c) = gcd (gcd a b) (gcd a c) :=
begin
  -- By gcd properties, both sides simplify to gcd(a, b, c)
  exact gcd_assoc a b c,
end
