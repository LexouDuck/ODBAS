import Mathlib.Data.Rat

-- Define the algebraic structure in question

-- Define the variables used to express the property
variables (a b c d : ℚ)
-- Define the infix operator in question
local notation `○` := (round)

-- Define the proposition
theorem {f x : ℚ} : ∃(x : ℚ) f(x) = x :=
begin
  -- TODO:proof
end
