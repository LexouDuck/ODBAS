import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Field

-- Let `p` be a prime number
variables {p : ℕ} [hp : Fact (Nat.Prime p)]

-- Define the finite field `𝔽_p` as `ZMod p`
def F_p := ZMod p

-- Define the operation `circ` as division
def circ (e a : F_p) : F_p := e / a

-- Theorem: For any `a : F_p`, there exists a unique `e : F_p` such that `circ e a = a`.
theorem exists_unique_e (a : F_p) (h : a ≠ 0) : ∃! e : F_p, circ e a = a :=
begin
  -- We know that `circ e a = a` is equivalent to `e / a = a` or `e = a * a`
  use a * a,
  split,
  -- Prove existence: `circ (a * a) a = a`
  { 
    rw [circ, ZMod.div_eq_mul_inv],
    field_simp [h], -- Simplify and use the fact that `a` is non-zero, hence invertible
    ring,           -- Simplify the expression
  },
  -- Prove uniqueness: Assume `circ e a = a` and show `e = a * a`
  { 
    intros e he,
    rw [circ, ZMod.div_eq_mul_inv] at he,
    field_simp [h] at he,
    -- To show `e = a * a`, note that `a ≠ 0` implies `a` has an inverse
    exact eq_of_mul_eq_mul_right (ne_of_gt (lt_of_le_of_ne (le_of_eq (ZMod.mul_inv_cancel h)) he)),
  },
end
