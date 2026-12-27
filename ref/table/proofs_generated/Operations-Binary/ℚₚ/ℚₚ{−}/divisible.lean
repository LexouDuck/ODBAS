import Mathlib.NumberTheory.Padics

-- Define the algebraic structure in question

-- Define the variables used to express the property
variables (a b c d : ℚₚ)
-- Define the infix operator in question
local notation `○` := (−)

-- Define the proposition
theorem {a b x y : ℚₚ} : ∃!(x : ℚₚ) x ○ a = b ∧ ∃!(y : ℚₚ) a ○ y = b :=
begin
  -- TODO:proof
end
