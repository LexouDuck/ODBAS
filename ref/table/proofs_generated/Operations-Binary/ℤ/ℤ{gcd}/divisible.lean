import Mathlib.Data.Int

-- Define the algebraic structure in question

-- Define the variables used to express the property
variables (a b c d : ℤ)
-- Define the infix operator in question
local notation `○` := (gcd)

-- Define the proposition
theorem {a b x y : ℤ} : ∃!(x : ℤ) x ○ a = b ∧ ∃!(y : ℤ) a ○ y = b :=
begin
  -- TODO:proof
end
