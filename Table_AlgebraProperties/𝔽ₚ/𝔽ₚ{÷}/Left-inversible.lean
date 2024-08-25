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

-- Let a be an arbitrary non-zero element of Fp
variables {a : Fp p}

-- Theorem: In a finite field, every non-zero element has a multiplicative inverse
theorem exists_inverse (a : Fp p) (h : a ≠ 0) : ∃ a_inv : Fp p, a * a_inv = 1 :=
begin
  -- Use the field's property to find the inverse
  exact ⟨a⁻¹, ZMod.mul_inv_cancel h⟩,
end

-- Theorem: Show that the multiplicative inverse satisfies a * a⁻¹ = 1
theorem inverse_property (a : Fp p) (h : a ≠ 0) : (exists_inverse a h).some * a = 1 :=
begin
  -- Extract the inverse from the `exists_inverse` theorem and show that it satisfies the property
  exact ZMod.mul_inv_cancel h,
end
