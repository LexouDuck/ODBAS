import Mathlib.Data.Bool

-- Define the algebraic structure in question
alias 𝔹 := Bool

-- Define the variables used to express the property
variables (a b c d : 𝔹)
-- Define the infix operator in question
local notation `○` := (⊢)

-- Define the proposition
theorem { : 𝔹} : irreflexive ∧ asymmetric ∧ transitive ∧ transitivity of incomparability :=
begin
  -- TODO:proof
end
