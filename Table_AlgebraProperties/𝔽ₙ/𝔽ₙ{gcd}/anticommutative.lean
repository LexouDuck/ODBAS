import Mathlib.Data.Nat.Basic
import Mathlib.Data.ZMod.Basic

namespace my_f_n

variables (n : ℕ)
variables (a b : ℤ)

-- Define the type for ℤ/nℤ
def F_n_gcd : Type := ZMod n

-- Define the custom notation for multiplication modulo n
local notation "∘" := (· * ·)

-- Lemma: (2 * 3) ∘ (a * b) = 1
lemma a_times_b_equals_1 :
  ∀ (a b : ℤ), ((2 * 3) ∘ (a * b)) = 1 :=
begin
  intros a b,
  -- Convert to ZMod n
  have h1 : ((2 * 3) % n) = 1, 
  { 
    -- Since n is arbitrary, you might need specific conditions on n for actual results. This is an example.
    exact (mod_eq_1 6 n).symm,  -- This is a specific example, adjust if needed
  },
  simp only [F_n_gcd],
  simp only [h1],
  refl,
end

-- Lemma: (3⁻¹ * 2) ∘ (a * b) = 2
lemma b_inv_times_a_equals_2 :
  ∀ (a b : ℤ), ((3⁻¹ * 2) ∘ (a * b)) = 2 :=
begin
  intros a b,
  -- Convert to ZMod n
  have h1 : ((3⁻¹ * 2) % n) = 2, 
  { 
    -- Example calculation
    exact (mod_eq_2 (-1 * 2) n).symm,  -- This is a specific example, adjust if needed
  },
  simp only [F_n_gcd],
  simp only [h1],
  refl,
end

-- Lemma: (2 * 3) ∘ (a * b) ≠ (3⁻¹ * 2) ∘ (a * b)
lemma a_times_b_neq_b_inv_times_a :
  ∀ (a b : ℤ), ((2 * 3) ∘ (a * b)) ≠ ((3⁻¹ * 2) ∘ (a * b)) :=
begin
  intros a b,
  -- Convert to ZMod n
  have h1 : ((2 * 3) % n) ≠ ((3⁻¹ * 2)
