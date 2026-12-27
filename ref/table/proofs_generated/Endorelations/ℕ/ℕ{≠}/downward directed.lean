import Mathlib.Data.Nat

-- Define the algebraic structure in question

-- Define the variables used to express the property
variables (a b c d : ℕ)
-- Define the infix operator in question
local notation `○` := (≠)

-- Define the proposition
theorem {a b x : ℕ} : ∃(x : ℕ) | x ○ a ∧ x ○ b :=
begin
  -- TODO:proof
end
