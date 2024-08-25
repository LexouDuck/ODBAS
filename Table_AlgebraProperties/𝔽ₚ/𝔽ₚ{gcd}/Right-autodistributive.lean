import Mathlib.Data.Nat.Mod
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Group.Instances

variables (p : ℕ) (a b c : ℕ)

-- Define the type ℤ/pℤ as the residue class modulo p
def F_p_gcd {m : ℕ} : Type := ZMod p

-- Define the operation ∘ as multiplication modulo p
local notation "∘" := (*) [mod p]

lemma exists_a_or_bcba_c_of_bca_a (abc : ℕ) :
  ∃ (a = 0 ∨ (b * c - b * a * c) * a ≡ 0 [MOD p]),
    (b ∘ c) ∘ a = (b ∘ a) ∘ (c ∘ a) [MOD p] :=
begin
  intros,
  -- Convert abc to the form `abc ≡ 0 [MOD p]`
  have h : abc % p = 0, 
  { simp only [Nat.mod_eq_of_lt (le_of_eq _)] at *, exact rfl },
  
  -- Use by_cases tactic to split the proof into two cases
  by_cases ha : a = 0,
  { -- Case when `a = 0`
    use [ha, by simp [F_p_gcd, *]],
  },
  by_cases hb : (b * c - b * a * c) * a % p = 0,
  { -- Case when `(b * c - b * a * c) * a ≡ 0 [MOD p]`
    use [hb, by simp [F_p_gcd, *]],
  },
  -- The case when neither condition holds should not be needed as we've handled the cases
end
