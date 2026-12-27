import Mathlib.Data.Nat

-- Define the algebraic structure in question

-- Define the variables used to express the property
variables (a b c d : ℕ)
-- Define the infix operator in question
local notation `○` := (sgn)

-- Define the proposition
theorem {f x : ℕ} : ∃(x : ℕ) f(x) = x :=
begin
  -- TODO:proof
end
