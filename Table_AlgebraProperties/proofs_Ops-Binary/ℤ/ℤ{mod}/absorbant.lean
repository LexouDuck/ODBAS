import Mathlib.Data.Int

-- Define the algebraic structure in question

-- Define the variables used to express the property
variables (a b c d : ℤ)
-- Define the infix operator in question
local notation `○` := (mod)

-- Define the proposition
theorem {a z : ℤ} : ∃(z : ℤ) a ○ z = z = z ○ a :=
begin
  -- TODO:proof
end
