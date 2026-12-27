import Mathlib.Algebra.Field
import Mathlib.NumberTheory.Padic

-- Define a specific finite field F_p
open Classical

example (p : ℕ) [Fact (Nat.Prime p)] (a : ℕ) (h : a ≠ 0) : ∃ b : ℕ, a * b = 1 :=
begin
  -- Assume p is a prime number
  let F := Fin p,
  let a : F := Fin.mk a (Nat.ModLt a (Nat.Prime.pos (Fact.out (Nat.Prime p)))),
  let b := Fin.inv a,
  use b,
  exact Fin.inv_eq_one_iff.2 h,
end
