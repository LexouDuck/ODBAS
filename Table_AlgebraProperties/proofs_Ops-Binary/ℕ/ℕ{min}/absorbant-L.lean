import Mathlib.Data.Nat

-- Define the algebraic structure in question

-- Define the variables used to express the property
variables (a b c d : ℕ)
-- Define the infix operator in question
local notation `○` := (min)

-- Define the proposition
theorem {a z : ℕ} : ∃(z : ℕ) z ○ a = z :=
begin
  -- TODO:proof
end
