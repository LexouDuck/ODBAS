import Mathlib.Algebra.Field
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

-- Define a finite field with `p` elements
-- We will use ZMod (integers mod p) as our finite field
variables (p : ℕ) [hp : Fact (Nat.Prime p)]

-- Define the field as ZMod p
def Fp : Type := ZMod p

-- The field instance
instance : Field (Fp p) :=
{ ..ZMod.field p hp.1 }

-- Let a and b be arbitrary elements of Fp
variables {a b : Fp p}

-- Theorem: In a finite field, every non-zero element has a multiplicative inverse
theorem exists_inverse (a : Fp p) (h : a ≠ 0) : ∃ a_inv : Fp p, a * a_inv = 1 :=
begin
  -- Use the field's property to find the inverse
  exact ⟨a⁻¹, ZMod.mul_inv_cancel h⟩,
end

-- Theorem: Division by a non-zero element
-- a / b = a * b⁻¹
theorem division_def (a b : Fp p) (h : b ≠ 0) : a / b = a * b⁻¹ :=
begin
  -- By definition, division is multiplication by the inverse
  refl,
end

-- Theorem: Show that the division operation is well-defined
theorem division_well_defined (a b : Fp p) (h : b ≠ 0) : (a / b) * b = a :=
begin
  -- By definition of division
  rw division_def a b h,
  -- Show that a / b * b = a
  exact ZMod.mul_inv_cancel h,
end

-- Theorem: Show that division by a non-zero element gives the correct result
theorem division_property (a b : Fp p) (h : b ≠ 0) : (a * b⁻¹) * b = a :=
begin
  -- Using the definition of division
  exact ZMod.mul_inv_cancel h,
end
