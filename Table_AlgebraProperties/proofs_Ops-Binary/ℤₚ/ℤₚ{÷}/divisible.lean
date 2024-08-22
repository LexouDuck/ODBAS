import Mathlib.NumberTheory.Padics

-- Define the algebraic structure in question

-- Define the variables used to express the property
variables (a b c d : ℤₚ)
-- Define the infix operator in question
local notation `○` := (÷)

-- Define the proposition
theorem {a b x y : ℤₚ} : ∃!(x : ℤₚ) x ○ a = b ∧ ∃!(y : ℤₚ) a ○ y = b :=
begin
  -- TODO:proof
end
