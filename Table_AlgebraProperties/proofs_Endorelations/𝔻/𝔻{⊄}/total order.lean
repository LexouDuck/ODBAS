import Mathlib.Data.Set
import Mathlib.SetTheory

-- Define the algebraic structure in question
alias 𝔻 := Set

-- Define the variables used to express the property
variables (a b c d : 𝔻)
-- Define the infix operator in question
local notation `○` := (⊄)

-- Define the proposition
theorem { : 𝔻} : reflexive ∧ antisymmetric ∧ transitive ∧ strongly connected :=
begin
  -- TODO:proof
end
