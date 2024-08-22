import Mathlib.NumberTheory.Padics

-- Define the algebraic structure in question

-- Define the variables used to express the property
variables (a b c d : ℤₚ)
-- Define the infix operator in question
local notation `○` := (√)

-- Define the proposition
theorem {a b c : ℤₚ} : a ○ b = a ○ c ⇒ b = c ∧ b ○ a = c ○ a ⇒ b = c :=
begin
  -- TODO:proof
end
