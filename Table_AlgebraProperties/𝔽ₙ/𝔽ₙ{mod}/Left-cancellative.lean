import data.nat.basic -- Import basic properties of natural numbers

-- Define a, b as natural numbers
variables (a b : ℕ)

-- Prove that modulo operation satisfies the given equation
example : (a % b) % a = a % (b % a) :=
begin
  -- Analyze the cases where a ≥ b and a < b
  by_cases ha : a ≥ b,
  { -- Case 1: a ≥ b
    simp [nat.mod_eq_of_lt (nat.mod_lt _ ha)] at *,
    exact nat.mod_mod _ _ },
  { -- Case 2: a < b
    simp [nat.mod_eq_of_lt (nat.mod_lt _ (nat.lt_of_le_of_lt (nat.zero_le _) ha))],
    exact nat.mod_mod _ _ },
end
