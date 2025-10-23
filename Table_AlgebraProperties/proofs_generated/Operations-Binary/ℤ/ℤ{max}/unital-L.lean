import Mathlib.Data.Int

-- Define the algebraic structure in question

-- Define the variables used to express the property
variables (a b c d : ℤ)
-- Define the infix operator in question
local notation `○` := (max)

-- Define the proposition
theorem {a e : ℤ} : ∃!(e : ℤ) e ○ a = a :=
begin
  -- TODO:proof
end
