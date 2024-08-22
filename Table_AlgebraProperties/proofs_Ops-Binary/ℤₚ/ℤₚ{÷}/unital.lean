import Mathlib.NumberTheory.Padics

-- Define the algebraic structure in question

-- Define the variables used to express the property
variables (a b c d : ℤₚ)
-- Define the infix operator in question
local notation `○` := (÷)

-- Define the proposition
theorem {a e : ℤₚ} : ∃!(e : ℤₚ) a ○ e = a = e ○ a :=
begin
  -- TODO:proof
end
