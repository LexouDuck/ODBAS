import Mathlib.Algebra.Field.Basic
import Mathlib.Data.Zmod.Basic
import Mathlib.Data.Fintype.Basic

-- Assume n is a prime, so Zmod n forms a field
variables {n : ℕ} [Fact (Nat.Prime n)]

-- Use Zmod n to define our finite field F
def F := Zmod n

-- Lean already has Zmod n as a field when n is prime
instance : Field F := Zmod.field n

-- Prove that for any non-zero element a in F, there exists an inverse a_inv such that a * a_inv = 1
theorem exists_inverse {a : F} (h : a ≠ 0) : ∃ (a_inv : F), a * a_inv = 1 :=
begin
  -- The existence of the inverse is guaranteed by the field structure of F (Zmod n)
  use a⁻¹,  -- Lean already defines this inverse in a field
  -- Field properties guarantee that a * a⁻¹ = 1
  exact mul_inv_cancel h,
end

-- Example usage showing that for all non-zero a, the inverse exists
example : ∀ (a : F), a ≠ 0 → ∃ (a_inv : F), a * a_inv = 1 :=
begin
  intros a h,
  -- Use the theorem we proved above
  exact exists_inverse h,
end
