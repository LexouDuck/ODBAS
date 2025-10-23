import Mathlib.Data.Nat.Basic
import Mathlib.Data.Int.Basic
import Mathlib.Algebra.BigOperators.Basic

-- Define a theorem stating that if a^2 ≡ b^2 (mod n), then a ≡ b or a ≡ -b (mod n)
theorem squares_congruent_mod (a b n : ℕ) (h : a^2 % n = b^2 % n) :
  a % n = b % n ∨ a % n = (n - b % n) % n :=
begin
  -- Use the assumption h: a^2 % n = b^2 % n
  -- This implies (a^2 - b^2) % n = 0, which can be factored as (a - b)(a + b) % n = 0
  have h1 : (a^2 - b^2) % n = 0,
  { rw ←Nat.sub_mod,
    rw h,
    exact Nat.zero_mod n },

  -- Factor the difference of squares
  have h2 : ((a - b) * (a + b)) % n = 0,
  { rw Nat.sub_square,
    exact h1 },

  -- This implies n divides (a - b) * (a + b)
  have h3 : n ∣ (a - b) * (a + b),
  { exact Nat.dvd_of_mod_eq_zero h2 },

  -- We now consider the implications of this divisibility
  cases Nat.dvd_or_dvd_of_dvd_mul h3 with hdiv1 hdiv2,

  -- Case 1: n divides (a - b), implying a ≡ b (mod n)
  { left,
    exact Nat.modeq_of_dvd hdiv1 },

  -- Case 2: n divides (a + b), implying a ≡ -b (mod n)
  { right,
    have : a % n = (n - b % n) % n,
    { rw ←Nat.mod_eq_of_lt (Nat.lt_of_sub_lt (Nat.mod_lt b n)),
      rw [Nat.mod_eq_of_lt (Nat.sub_lt_self _ (Nat.mod_lt _ _))],
      exact Nat.modeq_iff_dvd.2 hdiv2 },
    exact this }
end
