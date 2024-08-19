import algebra.field
import number_theory.padic

-- Define a specific finite field F_p
open_locale classical

example (p : ℕ) [fact p.prime] (a : ℕ) (h : a ≠ 0) : ∃ b : ℕ, a * b = 1 :=
begin
  -- Assume p is a prime number
  let F := fin p,
  let a : F := fin.mk a (nat.mod_lt a (nat.prime.pos (fact.out p.prime))),
  let b := fin.inv a,
  use b,
  exact fin.inv_eq_one_iff.2 (h),
end
(a ○ b) ○ a = a ○ (b ○ a)
