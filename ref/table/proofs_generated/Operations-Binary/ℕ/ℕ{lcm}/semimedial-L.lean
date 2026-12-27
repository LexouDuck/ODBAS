import Mathlib.Data.Nat

-- Define the algebraic structure in question

-- Define the variables used to express the property
variables (a b c d : ℕ)
-- Define the infix operator in question
local notation `○` := (lcm)

-- Define the proposition
theorem {a b c : ℕ} : (a ○ a) ○ (b ○ c) = (a ○ b) ○ (a ○ c) :=
begin
  -- TODO:proof
end
