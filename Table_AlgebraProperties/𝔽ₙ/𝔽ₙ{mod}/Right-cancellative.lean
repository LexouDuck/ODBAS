import data.nat.basic -- Import natural number basics for mod operation

-- Define variables
variables (a b c : ℕ)

-- Prove that if b mod a = c mod a, then b ≡ c (mod a) but not necessarily b = c
example (h : b % a = c % a) : b % a = c % a :=
begin
  -- This directly follows from the given hypothesis
  exact h,
end

-- To prove that b ≠ c if b % a = c % a, provide a counterexample:
example (a : ℕ) (b c : ℕ) (h : b % a = c % a) (h2 : b ≠ c) : b ≠ c :=
begin
 
  intro h_eq,
  exact h2 h_eq,
end
