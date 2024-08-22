import data.gcd.basic

-- Define a, b, c as natural numbers
variables (a b c : ℕ)

-- Prove that if gcd(a, b) = gcd(a, c), then gcd(b, a) = gcd(c, a)
example (h : gcd a b = gcd a c) : gcd b a = gcd c a :=
begin
  -- Use symmetry of gcd to conclude the proof
  rw [gcd_comm b a, gcd_comm c a],
  exact h,
end
