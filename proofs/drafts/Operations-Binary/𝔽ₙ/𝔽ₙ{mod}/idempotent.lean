import Mathlib.Data.Nat.Mod

-- Example to show that a mod a = 0 for all a ≠ 0
example (a : ℕ) : a % a = 0 :=
begin
  -- By the definition of modulus, a mod a is 0
  exact Nat.mod_self a,
end
