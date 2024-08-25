import Mathlib.Algebra.Field
import Mathlib.Algebra.CharP.Basic

open_locale classical -- to use classical logic

-- Define a finite field
variable (p : ℕ) [hp : Fact (Nat.Prime p)]

-- Assume a and b are elements of the finite field F_p
variable {a b : ZMod p}

-- Theorem: Multiplication is commutative in a finite field
theorem mul_comm : a * b = b * a :=
begin
  -- Use the fact that multiplication is commutative in fields
  exact ZMod.mul_comm a b,
end
