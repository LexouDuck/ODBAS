import Mathlib.Data.Bool

-- Define the algebraic structure in question
alias 𝔹 := Bool

-- Define the variables used to express the property
variables (a b c d : 𝔹)
-- Define the infix operator in question
local notation `○` := (⊥)

-- Define the proposition
theorem {a b c d : 𝔹} : (a ○ b) ∧ (c ○ d) ⇒ (a ○ c) ∨ (a ○ d) ∨ (b ○ c) ∨ (b ○ d) :=
begin
  -- TODO:proof
end
