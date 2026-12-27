import Mathlib.Data.Rat

-- Define the algebraic structure in question

-- Define the variables used to express the property
variables (a b c d : ℚ)
-- Define the infix operator in question
local notation `○` := (∨)

-- Define the proposition
theorem {a z : ℚ} : ∃(z : ℚ) a ○ z = z = z ○ a :=
begin
  -- TODO:proof
end
