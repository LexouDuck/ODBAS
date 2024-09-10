import Mathlib.Data.Rat

-- Define the algebraic structure in question

-- Define the variables used to express the property
variables (a b c d : ℚ)
-- Define the infix operator in question
local notation `○` := (trunc)

-- Define the proposition
theorem {a b f : ℚ} : a ≠ b ⇒ f(a) ≠ f(b) :=
begin
  -- TODO:proof
end
