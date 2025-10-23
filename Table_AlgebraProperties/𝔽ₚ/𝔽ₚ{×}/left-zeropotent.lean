import Mathlib.Algebra.Field
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic

-- Define a finite field structure
variables {p : ℕ} [Fact (Nat.Prime p)] -- p is a prime number
noncomputable theory
open Classical

-- Define the finite field F_p
def F_p : Type := ZMod p

instance : Field F_p := by apply_instance

-- Define multiplication operation
def mul (a b : F_p) : F_p := a * b

-- Prove that b * (a * a) = a * a
theorem multiplication_property (a b : F_p) : mul b (mul a a) = mul a a :=
begin
  -- Simplify the expressions
  have h : mul b (mul a a) = b * (a * a) := rfl,
  have h' : mul a a = a * a := rfl,

  -- Use the associativity of multiplication
  exact (mul_assoc b a a).symm.trans (mul_assoc a a b).symm.trans h',
end
