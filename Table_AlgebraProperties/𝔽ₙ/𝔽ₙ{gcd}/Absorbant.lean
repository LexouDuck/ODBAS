import Mathlib.Data.Nat.Basic
import Mathlib.Data.ZMod.Basic

namespace my_f_n

variables (n : ℕ)
variables (a z : ℤ)

def F_n_gcd : Type := ZMod n

local notation "∘" := (· * ·) -- Define the binary operation as multiplication modulo `n`

-- Define a lemma: For any integers `a` and `z`, there exists a `z` such that `a ∘ z = z`
lemma a_times_z_equals_z :
  ∀ (a z : ℤ), ∃ (z : ℤ), (z ∈ F_n_gcd n ∧ a ∘ z = z) :=
begin
  intros a z,
  -- Convert ℤ/nℤ to ZMod n
  have h1 : ∃ (z : ℤ), z % n = 0, by use 0,
  use 0,
  simp only [F_n_gcd, ZMod.zero_val],
  exact ⟨h1, by simp⟩,
end

-- Define a lemma: For any integers `a` and `z`, there exists a `z` such that `z ∘ a = z`
lemma z_times_a_equals_z :
  ∀ (a z : ℤ), ∃ (z : ℤ), (z ∈ F_n_gcd n ∧ z ∘ a = z) :=
begin
  intros a z,
  -- Convert ℤ/nℤ to ZMod n
  have h1 : ∃ (z : ℤ), z % n = 0, by use 0,
  use 0,
  simp only [F_n_gcd, ZMod.zero_val],
  exact ⟨h1, by simp⟩,
end

-- Define a lemma: For any integers `a` and `z`, there exists a `z` such that `a ∘ z = z` and `z ∘ a = z`
lemma a_times_z_equals_z_and_z_times_a_equals_z :
  ∀ (a z : ℤ), ∃ (z : ℤ), (z ∈ F_n_gcd n ∧ a ∘ z = z ∧ z ∘ a = z) :=
begin
  intros a z,
  -- Convert ℤ/nℤ to ZMod n
  have h1 : ∃ (z : ℤ), z % n = 0, by use 0,
  use 0,
  simp only [F_n_gcd, ZMod.zero_val],
  exact ⟨h1, by simp, by simp⟩,
end
