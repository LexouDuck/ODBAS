import data.zmod.basic
import group_theory.group_action.defs

-- We'll work with the finite field Z/pZ where p is a prime number
variables (p : ℕ) [fact p.prime]

-- In Lean, `zmod p` represents the finite field F_p
def Fp := zmod p

-- The theorem states that for every element a in F_p, there exists an element b in F_p such that a + b = 0
theorem Fp_add_inv : ∀ (a : Fp p), ∃ (b : Fp p), a + b = 0 :=
begin
  intro a,
  -- Take b to be the additive inverse of a
  use -a,
  -- By the properties of additive inverses, we have a + (-a) = 0
  exact add_left_neg a,
end
