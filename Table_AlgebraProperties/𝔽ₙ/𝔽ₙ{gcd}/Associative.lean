import Mathlib.Data.Nat.Basic
import Mathlib.Data.ZMod.Basic

namespace my_f_n

variables (n : ℕ)
variables (a b c : ℤ)

-- Define the type for ℤ/nℤ
def F_n_gcd : Type := ZMod n

-- Define custom notation for multiplication modulo n
local notation "∘" := (· * ·)

-- Lemma: Associativity of multiplication in ℤ/nℤ
lemma associativity_mod_p_lcm :
  ∀ a b c : ℤ, ((a ∘ b) ∘ c) = (a ∘ (b ∘ c)) :=
begin
  intros a b c,
  -- In ZMod n, multiplication is associative by default.
  -- Thus, we can use the associative property of multiplication directly.
  exact (ZMod.mul_assoc a b c).symm,
end
