import algebra.field
import data.finset

-- Define a finite field structure
variables {p : ℕ} [fact (nat.prime p)] -- p is a prime number
noncomputable theory
open_locale classical

-- Define the finite field F_p
def F_p : Type := ℤ/pℤ

instance : field F_p := by apply_instance

-- Define multiplication operation
def mul (a b : F_p) : F_p := a * b

-- Prove that b * (a * a) = a * a
theorem multiplication_property (a b : F_p) : mul b (mul a a) = mul a a :=
begin
  -- Simplify the expressions
  have h : mul b (mul a a) = b * (a * a) := rfl,
  have h' : mul a a = a * a := rfl,

  -- Now show equality
  exact (mul_assoc b a a).symm.trans (mul_assoc a a b).symm.trans h',
end
