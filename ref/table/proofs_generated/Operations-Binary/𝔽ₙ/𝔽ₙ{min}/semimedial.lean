import Mathlib.Data.Nat
import Mathlib.Data.ZMod
import Mathlib.Data.Finset
import Mathlib.Algebra.Field
import Mathlib.FieldTheory.Finite

-- Define the algebraic structure in question
def 𝔽ₙ { n } : Type := zmod n

-- Define the variables used to express the property
variables (a b c d : 𝔽ₙ)
-- Define the infix operator in question
local notation `○` := (min)

-- Define the proposition
theorem {a b c : 𝔽ₙ} : (a ○ a) ○ (b ○ c) = (a ○ b) ○ (a ○ c) ∧ (b ○ c) ○ (a ○ a) = (b ○ a) ○ (c ○ a) :=
begin
  -- TODO:proof
end
