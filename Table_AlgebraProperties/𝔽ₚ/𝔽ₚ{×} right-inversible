import algebra.field
import data.finset
import data.zmod.basic

open_locale classical

-- Define a finite field (assuming p is a prime and Zmod p is used as the finite field)
variables {p : ℕ} [hp : fact (nat.prime p)]

-- Define the finite field Zmod p
def Fp : Type := zmod p

-- Define the field structure on Zmod p
instance : field Fp :=
{ ..zmod.field p hp.out }

-- Prove that for any non-zero element in Fp, there exists an inverse
theorem exists_inverse {a : Fp} (ha : a ≠ 0) : ∃ (a_inv : Fp), a * a_inv = 1 :=
begin
  -- Use the fact that Fp is a field, so every non-zero element has an inverse
  exact exists_inv_of_ne_zero ha,
end
