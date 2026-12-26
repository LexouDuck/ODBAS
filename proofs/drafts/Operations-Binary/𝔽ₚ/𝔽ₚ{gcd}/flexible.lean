import Mathlib.Data.Nat.Basic
import Mathlib.Data.Int.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Group.Defs

variables (p : ℕ) (a b c : ℕ)

-- Define a type `F_p_gcd` which represents ℤ / pℤ as a type
def F_p_gcd {m : ℕ} : Type := ZMod p

-- Define a notation for modular multiplication
local infixl:70 " ∘ " := (· * ·) -- Note: `·` is used to specify arguments in infix notation

-- Lemma to prove associative property of modular multiplication
lemma assoc_mul_mod_p (a b c : F_p_gcd p) :
  (a ∘ b) ∘ c = a ∘ (b ∘ c) :=
begin
  -- Simplify using ring properties
  ring,
end
