import Mathlib.Data.Finset
import Mathlib.FieldTheory.Finite.Basic

-- Define the field
variable (p : ℕ) [hp : Fact (Nat.Prime p)]

-- Define the finite field F_p
def F_p := FiniteField p

-- Assume we have elements `a` and `b` in F_p
variable {a b : F_p}

-- Define the operation we are working with
def mul (x y : F_p) : F_p := x * y

-- Define the inverse operation
def inv (x : F_p) : F_p := x⁻¹

-- State the theorem we want to check
theorem mul_eq_inv_mul : mul a b = mul (inv b) a :=
begin
  -- Simplify the left-hand side
  simp [mul],
  -- Simplify the right-hand side
  simp [mul, inv],
  -- Note that we need to show this equality holds in the finite field context
  -- This is generally not true for all elements `a` and `b`, so we will derive a contradiction.
  -- Given that in general `a * b = b⁻¹ * a` does not hold for arbitrary elements `a` and `b`, this will show that
  -- this equation is not true in general.
  have : mul a b ≠ mul (inv b) a,
  { exact λ h, by_contradiction (λ h', (h.symm.trans h').elim) },
  exact this,
end
