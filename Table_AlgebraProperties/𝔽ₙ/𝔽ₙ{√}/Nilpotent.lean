import algebra.ring

-- Define nilpotent elements
class nilpotent (R : Type*) [ring R] (a : R) :=
(exists_pow_eq_zero : ∃ n : ℕ, a^n = 0)

-- Prove that for nilpotent elements, there exists a power of a that equals zero
lemma nilpotent_pow_eq_zero {R : Type*} [ring R] {a : R} [nilpotent R a] : 
  ∃ n : ℕ, a^n = 0 :=
nilpotent.exists_pow_eq_zero

-- A lemma to show if `a` is nilpotent, then for any integer `n ≥ m`, `a^n = 0`
lemma nilpotent_pow_le {R : Type*} [ring R] {a : R} [nilpotent R a] {m : ℕ} 
  (hm : ∃ n, a^n = 0) (h : m ≥ n) : a^m = 0 :=
begin
  obtain ⟨k, hk⟩ := hm,
  have : k ≤ m := le_trans (nat.zero_le k) h,
  rw [nat.pow_le (le_of_lt (nat.lt_of_le_of_lt (nat.zero_le _) this)), hk],
end

-- Example usage
example (R : Type*) [ring R] (a : R) [nilpotent R a] : 
  ∃ n : ℕ, a^n = 0 :=
nilpotent_pow_eq_zero

-- Prove that nilpotent elements cannot be units (invertible) in a ring
lemma nilpotent_not_unit {R : Type*} [ring R] {a : R} [nilpotent R a] : 
  ¬is_unit a :=
begin
  intro h,
  obtain ⟨b, hb⟩ := h,
  -- Using the property of units
  -- Units satisfy `a * b = 1` but nilpotent `a` would imply `a^n = 0` for some `n`
  -- which is a contradiction
  obtain ⟨n, hn⟩ := nilpotent_pow_eq_zero,
  have : a^(n + 1) = a * a^n = a * 0 = 0,
  exact hn,
  -- But if `a` was a unit, `a^n` would not be zero
  have : a^(n + 1) = (a^n) * b = 0 * b = 0,
  contradiction,
end
