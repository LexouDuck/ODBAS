/-! The step of the Collatz conjecture. -/

namespace Odbas

/-- Half of an even number, and three times an odd one, plus 1. -/
def collatz (n : Nat) : Nat := if n % 2 = 0 then n / 2 else 3 * n + 1

theorem collatz_even (n : Nat) : collatz (2 * n) = n := by unfold collatz; split <;> omega
theorem collatz_eq_zero {n : Nat} (h : collatz n = 0) : n = 0 := by unfold collatz at h; split at h <;> omega

/-- 1, 2 and 4 follow each other for ever, and 8 and 16 get there. -/
def Falling (n : Nat) : Prop := n = 16 ∨ n = 8 ∨ n = 4 ∨ n = 2 ∨ n = 1 ∨ n = 5
theorem falling {n : Nat} (h : Falling n) : Falling (collatz n) := by
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [Falling, collatz]

end Odbas
