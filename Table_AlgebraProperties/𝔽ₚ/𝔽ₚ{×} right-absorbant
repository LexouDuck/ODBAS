import data.nat.basic
import data.zmod.basic

-- Define the finite field ℤ/pℤ, where p is prime.
def Fp (p : ℕ) [fact (nat.prime p)] := zmod p

-- The theorem: For any a in Fp, there exists a z in Fp such that a * z = z.
theorem exists_z_in_Fp (p : ℕ) [fact (nat.prime p)] (a : Fp p) : ∃ z : Fp p, a * z = z :=
begin
  -- Use `z = 0` as the candidate.
  use 0,
  -- Show that `a * 0 = 0` holds in Fp.
  rw mul_zero,
end
