import data.nat.basic -- Import basic module for natural number operations

-- Example to show that a mod a = 0 for all a ≠ 0
example (a : ℕ) : a % a = 0 :=
begin
  -- By the definition of modulus, a mod a is 0
  exact nat.mod_self a,
end
