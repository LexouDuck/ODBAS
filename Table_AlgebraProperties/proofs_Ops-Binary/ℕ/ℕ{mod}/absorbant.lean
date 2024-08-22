import Mathlib.Data.Nat

-- Define the algebraic structure in question

-- Define the variables used to express the property
variables (a b c d : ℕ)
-- Define the infix operator in question
local notation `○` := (mod)

-- Define the proposition
theorem {a z : ℕ} : ∃(z : ℕ) a ○ z = z = z ○ a :=
begin
  -- TODO:proof
end
