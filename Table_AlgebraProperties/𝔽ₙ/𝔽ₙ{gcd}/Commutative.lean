import data.nat
import data.zmod.basic

namespace my_f_n

variables (n : ℕ)
variables (a b : ℤ)

def F_n_gcd {n} : Type := ℤ/nℤ

local notation `∘` := (*) [mod n]

lemma commutativity_mod_p :
  ∀ a b, ((a ∘ b) = (b ∘ a)) :=
begin
  intros,
  simp only [F_n_gcd],
  rw ← nat.gcd_eq_iff,
  have h1 : (a * b) ≡ (b * a) mod n, by apply @mod_mul_comm a b,
  simp only [h1], refl,
end
