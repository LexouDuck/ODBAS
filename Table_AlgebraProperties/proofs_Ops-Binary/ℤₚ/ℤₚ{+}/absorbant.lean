import Mathlib.NumberTheory.Padics

-- Define the algebraic structure in question

-- Define the variables used to express the property
variables (a b c d : ℤₚ)
-- Define the infix operator in question
local notation `○` := (+)

-- Define the proposition
theorem {a z : ℤₚ} : ∃(z : ℤₚ) a ○ z = z = z ○ a :=
begin
  -- TODO:proof
end
