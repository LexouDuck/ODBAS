import Mathlib.Data.Nat.Mod

-- Define a, b as natural numbers
variables (a b : ℕ)

-- Prove that modulo operation satisfies the given equation
example : (a % b) % a = a % (b % a) :=
begin
  -- Analyze the cases where a ≥ b and a < b
  by_cases ha : a ≥ b,
  { -- Case 1: a ≥ b
    simp only [Nat.mod_eq_of_lt (Nat.mod_lt _ ha)] at *,
    exact Nat.mod_mod _ _ },
  { -- Case 2: a < b
    simp only [Nat.mod_eq_of_lt (Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) ha))],
    exact Nat.mod_mod _ _ },
end
