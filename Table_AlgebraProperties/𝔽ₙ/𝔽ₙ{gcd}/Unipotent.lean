import data.nat
import data.zmod.basic

namespace my_f_n

variables (n : ℕ)
variables (a b : ℤ)

def F_n_gcd {n} : Type := ℤ/nℤ

local notation `∘` := (*) [mod n]

lemma idempotence_mod_p :
  ∀ a, ((a ∘ a) = a) :=
begin
  intros,
  simp only [F_n_gcd],
  rw ← nat.gcd_eq_iff,
  have h1 : (a * a) ≡ a mod n, by simp [mod_eq_of_dvd_iff],
  have h2 : ∀ x, x * x = x, by intros; ring,
  rw [← h1, ← h2], simp only [F_n_gcd],
end

lemma idempotence_mod_p_comm :
  ∀ a b, ((a ∘ a) = (b ∘ b)) :=
begin
  intros,
  simp only [F_n_gcd],
  have h1 : (a * a) ≡ (b * b) mod n, by apply @idempotence_mod_p a; apply @idempotence_mod_p b,
  simp only [h1], refl,
end
