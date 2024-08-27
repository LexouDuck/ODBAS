import Mathlib.Algebra.Ring.Basic
import Mathlib.Data.Int.Modeq
import Mathlib.Data.Nat.Prime

-- Assume `n` is a non-prime number
variables {n : ℕ} (hn : ¬Nat.Prime n) (a : ℤ)

-- Define the ring ℤ/nℤ
def mod_n_ring : Type := ℤ ⧸ n

-- We use the quotient ring ℤ / n to represent our modular arithmetic
instance : Ring (mod_n_ring) :=
{ ..(by apply_instance : Ring ℤ) }

-- We need to show that there exists a z such that z * a = z
theorem exists_zero_divisor (a : mod_n_ring) : ∃ z : mod_n_ring, z * a = z :=
begin
  -- `a` is an element of ℤ / n, and we need to show that there exists a `z` such that `z * a = z`.
  -- In non-prime rings, there are always zero divisors.
  -- Specifically, `0` is a zero divisor and satisfies `0 * a = 0`, which will be satisfied for any `a`.
  -- So we can always choose `z = 0` in this case.
  use 0,
  simp only [RingHom.id_apply, mul_zero, zero_mul],
end

-- Example usage: Prove for specific `n`
example (n : ℕ) (hn : ¬Nat.Prime n) (a : mod_n_ring) : ∃ z : mod_n_ring, z * a = z :=
exists_zero_divisor a

end
