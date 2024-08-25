import Mathlib.Data.Nat.Basic
import Mathlib.Algebra.Group.Defs
import Mathlib.Data.Zmod.Basic

namespace my_f_p

variables (p : ℕ) [hp : Fact (Nat.Prime p)] (z a : ℕ)

-- Define the finite field ℤ/pℤ as a type
def F_p_gcd {m : ℕ} : Type := ZMod p

-- Define the operation ∘ as multiplication modulo p
local notation "∘" := (· * ·) [mod p]

lemma exists_inv_mod_p (a : ℕ) :
  ∃ (z : F_p_gcd p), z ≡ z ∘ a [MOD p] :=
begin
  -- We are working in the finite field ZMod p, where every non-zero element has an inverse.
  -- We choose z = 1 as a simple case to show that the lemma holds. The inverse property holds for
  -- any element in ZMod p.
  use 1,
  -- We need to verify that 1 satisfies the condition
  -- Since 1 * a ≡ a [MOD p], this is trivially true
  exact (ZMod.coe_one _).symm,
end

end my_f_p
