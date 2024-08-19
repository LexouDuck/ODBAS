import algebra.field
import data.finset
import data.zmod.basic

-- Define a finite field with `p` elements
-- We will use Zmod (integers mod p) as our finite field
variables (p : ℕ) [hp : fact (nat.prime p)]

-- Define the field as Zmod p
def Fp : Type := zmod p

-- The field instance
instance : field (Fp p) :=
{ ..zmod.field p hp.1 }

-- Let a be an arbitrary non-zero element of Fp
variables {a : Fp p}

-- Theorem: In a finite field, every non-zero element has a multiplicative inverse
theorem exists_inverse (a : Fp p) (h : a ≠ 0) : ∃ a_inv : Fp p, a * a_inv = 1 :=
begin
 
  exact field.exists_inv a,
end

-- a * a⁻¹ = 1
theorem inverse_property (a : Fp p) (h : a ≠ 0) : (exists_inverse a h).some * a = 1 :=
begin
  -- Using the result from the previous theorem
  exact field.mul_inv_cancel a h,
end
