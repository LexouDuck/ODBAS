import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.GroupAction.Defs

-- We'll work with the finite field Z/pZ where p is a prime number
variables {p : ℕ} [hp : Nat.Prime p]

-- In Lean 4, `ZMod p` represents the finite field F_p
def Fp := ZMod p

-- The theorem states that for every element a in F_p, there exists an element b in F_p such that a + b = 0
theorem Fp_add_inv (a : Fp) : ∃ (b : Fp), a + b = 0 := by
  -- Take b to be the additive inverse of a
  use -a
  -- By the properties of additive inverses, we have a + (-a) = 0
  exact ZMod.add_left_neg a

end
