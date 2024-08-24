import Mathlib.Data.Nat.Basic
import Mathlib.Data.ZMod.Basic

namespace my_f_n

variables (n : ℕ)
variables (a b : ℤ)

def F_n_gcd : Type := ZMod n

-- Define the operation using Lean 4’s `ZMod` notation
local infix ` ∘ ` := (· * ·) -- ZMod multiplication

lemma commutativity_mod_p :
  ∀ a b : ZMod n, a ∘ b = b ∘ a :=
begin
  intros a b,
  -- By commutativity of multiplication in ZMod
  exact (ZMod.mul_comm a b),
end
