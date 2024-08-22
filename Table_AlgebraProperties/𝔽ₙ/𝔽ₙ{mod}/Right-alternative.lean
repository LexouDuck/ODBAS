import data.nat.modeq

-- Define n as a natural number
variables (n : ℕ) (a b : ℕ)

-- Prove that the right-hand side is undefined for modulo 0
example : b % (a % a) = b % 0 :=
begin
  -- a % a = 0, so b % (a % a) = b % 0, which is undefined
  exact nat.mod_zero b,
end
