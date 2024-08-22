import data.nat
import data.zmod.basic

variables (n : ℕ)
variables (a b c : ℤ)

def F_n_gcd {n} : Type := ℤ/nℤ

local notation `∘` := (*) [mod n]

lemma associativity_mod_p_lcm :
  ∀ a b c, ((a ∘ b) ∘ c) = (a ∘ (b ∘ c)) :=
begin
  intros,
  simp only [F_n_gcd],
  rw ← nat.gcd_eq_iff,
  have h1 : ((a * b) * c) ≡ a * (b * c) mod n, by simp [mod_eq_of_dvd_iff],
  have h2 : ∀ x y z, x * (y * z) = (x * y) * z, by intros; ring,
  rw [← h1, ← h2], simp only [F_n_gcd],
end
