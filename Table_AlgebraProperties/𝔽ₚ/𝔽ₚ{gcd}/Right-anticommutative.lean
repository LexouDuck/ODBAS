import Mathlib.Data.Nat.Mod
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Group.Instances

variables (p : ℕ) (a b : ℕ)

-- Define the type ℤ/pℤ as the residue class modulo p
def F_p_gcd {m : ℕ} : Type := ZMod p

-- Define the operation ∘ as multiplication modulo p
local notation "∘" := (*) [mod p]

lemma commutativity_mod_p :
  a ∘ b = (b⁻¹) ∘ a :=
begin
  -- `simp` tactic will automatically handle the modular arithmetic and the group structure
  simp only [F_p_gcd, *],
  -- Use the `ring` tactic to handle ring properties
  ring,
end
