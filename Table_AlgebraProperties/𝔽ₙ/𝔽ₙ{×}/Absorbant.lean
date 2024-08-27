import Mathlib.Algebra.Ring.Basic

-- Define a ring with a multiplicative identity
variables {R : Type*} [Ring R] [Nontrivial R]

-- Theorem: In any non-trivial ring with a multiplicative identity, there exists
-- an element `z` such that for any element `a`, `a * z = z` and `z * a = z` hold.
theorem exists_multiplicative_identity (a : R) : ∃ (z : R), a * z = z ∧ z * a = z :=
begin
  -- By definition, the ring `R` has a multiplicative identity, denoted by `1`
  use 1, -- We choose `1` as our candidate for `z`

  -- Prove that `1` satisfies the required property
  split,
  -- Prove `a * 1 = 1`:
  exact mul_one a,
  
  -- Prove `1 * a = a`:
  exact one_mul a,
end
