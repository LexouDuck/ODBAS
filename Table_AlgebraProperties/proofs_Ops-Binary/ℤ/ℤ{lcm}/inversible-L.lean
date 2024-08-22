import Mathlib.Data.Int

-- Define the algebraic structure in question

-- Define the variables used to express the property
variables (a b c d : ℤ)
-- Define the infix operator in question
local notation `○` := (lcm)

-- Define the proposition
theorem {a e : ℤ} : ∃(a⁻¹ : ℤ) a⁻¹ ○ a = e :=
begin
  -- TODO:proof
end
