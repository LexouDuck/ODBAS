import Mathlib.Data.Rat

-- Define the algebraic structure in question

-- Define the variables used to express the property
variables (a b c d : ℚ)
-- Define the infix operator in question
local notation `○` := (∨)

-- Define the proposition
theorem {a b x : ℚ} : ∃!(x : ℚ) x ○ a = b :=
begin
  -- TODO:proof
end
