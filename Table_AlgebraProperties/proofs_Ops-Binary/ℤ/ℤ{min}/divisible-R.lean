import Mathlib.Data.Int

-- Define the algebraic structure in question

-- Define the variables used to express the property
variables (a b c d : ℤ)
-- Define the infix operator in question
local notation `○` := (min)

-- Define the proposition
theorem {a b y : ℤ} : ∃!(y : ℤ) a ○ y = b :=
begin
  -- TODO:proof
end
