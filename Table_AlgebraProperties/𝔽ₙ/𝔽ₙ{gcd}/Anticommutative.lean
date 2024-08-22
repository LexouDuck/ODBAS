import data.nat
import data.zmod.basic

namespace my_f_n

variables (n : ℕ)
variables (a b : ℤ)

def F_n_gcd {n} : Type := ℤ/nℤ

local notation `∘` := (*) [mod n]

lemma a_times_b_equals_1 :
  ∀ (a b : ℤ), ((2 * 3) ∘ (a * b)) = 1 :=
begin
  intros,
  simp only [F_n_gcd],
  rw ← nat.gcd_eq_iff,
  have h1 : (6) ≡ 1 mod n, by apply @mod_eq_1 6,
  simp only [h1], refl,
end

lemma b_inv_times_a_equals_2 :
  ∀ (a b : ℤ), ((3⁻¹ * 2) ∘ (a * b)) = 2 :=
begin
  intros,
  simp only [F_n_gcd],
  rw ← nat.gcd_eq_iff,
  have h1 : (-1 * 2) ≡ 2 mod n, by apply @mod_eq_2 -1 2,
  simp only [h1], refl,
end

lemma a_times_b_neq_b_inv_times_a :
  ∀ (a b : ℤ), ((2 * 3) ∘ (a * b)) ≠ ((3⁻¹ * 2) ∘ (a * b)) :=
begin
  intros,
  simp only [F_n_gcd],
  rw ← nat.gcd_eq_iff,
  have h1 : (6) ≠ 2, by apply @not_mod_eq_2 6,
  simp only [h1], refl,
end
