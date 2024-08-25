import Mathlib.Data.Nat.Basic
import Mathlib.Data.ZMod.Basic

-- Define the finite field ℤ/pℤ, where p is prime.
def Fp (p : ℕ) [Fact (Nat.Prime p)] := ZMod p

-- The theorem: For any a in Fp, there exists a z in Fp such that a * z = z.
theorem exists_z_in_Fp (p : ℕ) [Fact (Nat.Prime p)] (a : Fp p) : ∃ z : Fp p, a * z = z :=
begin
  -- Use `z = 0` as the candidate.
  use 0,
  -- Show that `a * 0 = 0` holds in Fp.
  rw [ZMod.mul_zero],
end
