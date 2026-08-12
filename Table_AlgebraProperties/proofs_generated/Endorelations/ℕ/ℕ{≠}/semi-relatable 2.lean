import Mathlib.Data.Nat

-- Define the algebraic structure in question

-- Define the variables used to express the property
variables (a b c d : ℕ)
-- Define the infix operator in question
local notation `○` := (≠)

-- Define the proposition
theorem {a b c d : ℕ} : (a ○ b ○ c) ⇒ (a ○ d) ∨ (b ○ d) ∨ (c ○ d) :=
begin
  -- TODO:proof
end
