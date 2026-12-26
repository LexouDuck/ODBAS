import Mathlib.Data.Nat.Gcd
import Mathlib.Data.Nat.Basic

theorem gcd_no_inverse (a : ℕ) (h : a ≠ 0) : ¬ ∃ b, Nat.gcd a b = 0 :=
begin
  -- Assume there exists some b such that gcd(a, b) = 0
  intro H,
  cases H with b hb,

  -- Use the property of gcd that gcd(a, b) = 0 iff both a = 0 and b = 0
  have h_gcd_zero : a = 0 ∧ b = 0,
  { exact Nat.gcd_eq_zero_iff.1 hb },

  -- Extract the first part of the conjunction
  cases h_gcd_zero with h1 h2,

  -- Contradiction: a ≠ 0 by assumption
  exact h h1,
end
