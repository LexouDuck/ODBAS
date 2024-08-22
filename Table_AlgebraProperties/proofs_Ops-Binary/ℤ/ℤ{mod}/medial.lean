import Mathlib.Data.Int

-- Define the algebraic structure in question

-- Define the variables used to express the property
variables (a b c d : ℤ)
-- Define the infix operator in question
local notation `○` := (mod)

-- Define the proposition
theorem {a b c d : ℤ} : (a ○ b) ○ (c ○ d) = (a ○ c) ○ (b ○ d) :=
begin
  -- TODO:proof
end
