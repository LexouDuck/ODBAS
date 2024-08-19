import data.finset
import field_theory.finite.basic

-- Define the field
variables (p : ℕ) [hp : fact p.prime]

-- Define the finite field F_p
def F_p := finite_field p

-- Assume we have elements `a` and `b` in F_p
variables {a b : F_p}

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

end
