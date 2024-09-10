import Mathlib.Data.Nat

-- Define the algebraic structure in question

-- Define the variables used to express the property
variables (a b c d : ℕ)
-- Define the infix operator in question
local notation `○` := (>)

-- Define the proposition
theorem {a b c d : ℕ} : (a ○ b) ∧ (c ○ d) ⇒ (a ○ c) ∨ (a ○ d) ∨ (b ○ c) ∨ (b ○ d) :=
begin
  -- TODO:proof
end
