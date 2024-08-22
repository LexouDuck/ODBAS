import Mathlib.NumberTheory.Padics

-- Define the algebraic structure in question

-- Define the variables used to express the property
variables (a b c d : ℚₚ)
-- Define the infix operator in question
local notation `○` := (+)

-- Define the proposition
theorem {a z : ℚₚ} : ∃(z : ℚₚ) a ○ z = z = z ○ a :=
begin
  -- TODO:proof
end
