import Mathlib.Data.Bool

-- Define the algebraic structure in question
alias 𝔹 := Bool

-- Define the variables used to express the property
variables (a b c d : 𝔹)
-- Define the infix operator in question
local notation `○` := (⊥)

-- Define the proposition
theorem {a b c d : 𝔹} : (a ○ b ○ c) ⇒ (a ○ d) ∨ (b ○ d) ∨ (c ○ d) :=
begin
  -- TODO:proof
end
