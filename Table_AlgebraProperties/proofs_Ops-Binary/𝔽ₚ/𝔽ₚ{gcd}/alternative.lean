import Mathlib.Data.Nat
import Mathlib.Data.ZMod
import Mathlib.Data.Finset
import Mathlib.Algebra.Field
import Mathlib.FieldTheory.Finite

-- Define the algebraic structure in question
def 𝔽ₚ {p n} : Type := ℤ/((p+1)*n)%ℤ

-- Define the variables used to express the property
variables (a b c d : 𝔽ₚ)
-- Define the infix operator in question
local notation `○` := (gcd)

-- Define the proposition
theorem {a b : 𝔽ₚ} : (a ○ a) ○ b = a ○ (a ○ b) ∧ (b ○ a) ○ a = b ○ (a ○ a) :=
begin
  -- TODO:proof
end
