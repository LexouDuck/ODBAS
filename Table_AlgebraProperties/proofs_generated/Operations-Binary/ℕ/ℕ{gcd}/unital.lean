import Mathlib.Data.Nat

-- Define the algebraic structure in question

-- Define the variables used to express the property
variables (a b c d : ℕ)
-- Define the infix operator in question
local notation `○` := (gcd)

-- Define the proposition
theorem {a e : ℕ} : ∃!(e : ℕ) a ○ e = a = e ○ a :=
begin
  -- TODO:proof
end
