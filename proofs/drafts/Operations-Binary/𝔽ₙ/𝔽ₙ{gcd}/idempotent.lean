import Mathlib.Data.Nat.Basic
import Mathlib.Data.ZMod.Basic

variables (n : ℕ)
variables (a : ℤ)

def F_n_gcd : Type := ZMod n

local notation "∘" := (· * ·) [mod n]

lemma idempotence_mod_p :
  ∀ a : ZMod n, a ∘ a = a :=
begin
  intros a,
  simp only [F_n_gcd],
  -- Simplify the expression (a * a) mod n
  have h1 : (a * a) % n = a % n,
  { simp [Nat.mod_eq_of_dvd_iff] },
  -- Simplify using the fact that a * a = a in ZMod
  exact h1,
end
