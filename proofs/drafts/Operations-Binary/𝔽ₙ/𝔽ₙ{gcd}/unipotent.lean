import Mathlib.Data.Nat.Basic
import Mathlib.Data.ZMod.Basic

variables (n : ℕ)
variables (a b : ℤ)

def F_n_gcd : Type := ℤ ⧸ nℤ

local notation "∘" := (*) [mod n]

lemma idempotence_mod_p :
  ∀ a, (a ∘ a) = a :=
begin
  intros a,
  -- Simplify expressions involving modulo
  simp only [F_n_gcd, ZMod.mul_eq_zero_iff, ZMod.coe_eq],
  -- We use the fact that a * a ≡ a (mod n) simplifies to a = a in the quotient
  have h1 : a * a ≡ a (mod n), by simp [Nat.mod_eq_of_dvd_iff],
  -- The fact that a * a = a directly follows in ZMod context
  exact h1,
end

lemma idempotence_mod_p_comm :
  ∀ a b, (a ∘ a) = (b ∘ b) :=
begin
  intros a b,
  -- Simplify expressions involving modulo
  simp only [F_n_gcd, ZMod.mul_eq_zero_iff, ZMod.coe_eq],
  -- We need to prove that a * a ≡ b * b (mod n) holds, which simplifies to the original claim
  have h1 : a * a ≡ b * b (mod n), by simp [idempotence_mod_p n a, idempotence_mod_p n b],
  -- We use the fact that a * a = a and b * b = b
  exact h1,
end
