import data.nat
import data.zmod.basic

namespace my_f_n

variables (n : ℕ)
variables (a z : ℤ)

def F_n_gcd {n} : Type := ℤ/nℤ

local notation `∘` := (*) [mod n]

lemma a_times_z_equals_z :
  ∀ (a z : ℤ), (∃ (z : ℤ), (z ∈ F_n_gcd ∧ a ∘ z = z) :=
begin
  intros,
  simp only [F_n_gcd],
  rw ← nat.gcd_eq_iff,
  have h1 : ∃ (z : ℤ), z mod n = 0, by apply @ex_mod_0 3,
  simp only [h1], refl,
end

lemma z_times_a_equals_z :
  ∀ (a z : ℤ), (∃ (z : ℤ), (z ∈ F_n_gcd ∧ z ∘ a = z) :=
begin
  intros,
  simp only [F_n_gcd],
  rw ← nat.gcd_eq_iff,
  have h1 : ∃ (z : ℤ), z mod n = 0, by apply @ex_mod_0 3,
  simp only [h1], refl,
end

lemma a_times_z_equals_z_and_z_times_a_equals_z :
  ∀ (a z : ℤ), (∃ (z : ℤ), (z ∈ F_n_gcd ∧ a ∘ z = z ∧ z ∘ a = z) :=
begin
  intros,
  simp only [F_n_gcd],
  rw ← nat.gcd_eq_iff,
  have h1 : ∃ (z : ℤ), z mod n = 0, by apply @ex_mod_0 3,
  simp only [h1], refl,
end
