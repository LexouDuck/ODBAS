import Mathlib.Data.Rat

-- Define the algebraic structure in question

-- Define the variables used to express the property
variables (a b c d : ℚ)
-- Define the infix operator in question
local notation `○` := (÷)

-- Define the proposition
theorem {a b x y : ℚ} : ∃!(x : ℚ) x ○ a = b ∧ ∃!(y : ℚ) a ○ y = b :=
begin
  -- TODO:proof
end
