import data.nat.basic -- Import basic natural number operations

-- Define variables for the problem
variables (b c a : ℕ)

-- Prove that if b ≡ c (mod a), then b % a = c % a
example (h : b ≡ c [MOD a]) : b % a = c % a :=
begin
  -- Use the definition of congruence modulo
  exact congr_mod h,
end
