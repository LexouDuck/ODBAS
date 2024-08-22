import data.nat.basic

-- Example proving non-commutativity of mod operation
example (a b : ℕ) : a % b ≠ b % a :=
begin
  -- Choose specific values for a and b where the mod operation is not commutative
  let a := 5,
  let b := 3,
  have h₁ : a % b = 2 := nat.mod_eq_of_lt (show 5 < 3 * 2, by norm_num),
  have h₂ : b % a = 3 := nat.mod_eq_of_lt (show 3 < 5, by norm_num),
  -- Since 2 ≠ 3, the operation is not commutative
  exact ne_of_eq_of_ne h₁ h₂ (by norm_num),
end
