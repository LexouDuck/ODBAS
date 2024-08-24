import Mathlib.Data.Nat.Basic
import Mathlib.Data.Int.Basic
import Mathlib.Algebra.BigOperators.Basic

-- Define a theorem stating that if a^2 ≡ b^2 (mod n), then a ≡ b or a ≡ -b (mod n)
theorem squares_congruent_mod (a b n : ℕ) (h : a^2 % n = b^2 % n) :
  a % n = b % n ∨ a % n = (n - b % n) % n :=
begin
  -- We use the fact that a^2 ≡ b^2 (mod n) implies (a - b)(a + b) ≡ 0 (mod n)
  have h1 : (a - b) * (a + b) % n = 0,
  { rw [← Nat.ModEqZero, Nat.ModEqZero] at h,
    exact h },

  -- This implies that n divides (a - b) * (a + b)
  have h2 : n ∣ (a - b) * (a + b),
  { exact Nat.Dvd.mul_of_dvd_left (Nat.Dvd.of_mod_eq_zero h1) _ },

  -- We need to show that n divides (a - b) or n divides (a + b)
  cases h2 with k hk,
  cases hk with hk1 hk2,

  -- Case where n divides (a - b)
  -- If n divides (a - b), then a ≡ b (mod n)
  left,
  exact Nat.ModEq.of_dvd (Nat.Dvd.sub_right hk1),

  -- Case where n divides (a + b)
  -- If n divides (a + b), then a ≡ -b (mod n)
  right,
  exact Nat.ModEq.of_dvd (Nat.Dvd.sub_left hk2),
end
