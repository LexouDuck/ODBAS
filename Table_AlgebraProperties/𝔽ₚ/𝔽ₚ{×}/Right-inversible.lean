import Mathlib.Algebra.Field
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

-- Define a finite field (assuming p is a prime and ZMod p is used as the finite field)
variables {p : ℕ} [hp : Fact (Nat.Prime p)]

-- Define the finite field ZMod p
def Fp : Type := ZMod p

-- Define the field structure on ZMod p
instance : Field Fp :=
{ ..ZMod.field p hp.out }

-- Prove that for any non-zero element in Fp, there exists an inverse
theorem exists_inverse {a : Fp} (ha : a ≠ 0) : ∃ a_inv : Fp, a * a_inv = 1 :=
begin
  -- Use the fact that Fp is a field, so every non-zero element has an inverse
  exact exists_inv_of_ne_zero ha,
end
