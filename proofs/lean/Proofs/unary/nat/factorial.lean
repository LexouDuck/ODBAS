import Odbas

/-! (ℕ, …!) -/

namespace unary.nat.factorial
open Odbas Odbas.Unary

theorem closed : Closed Odbas.Nat.factorial := by intros; grind
theorem identity : ¬ Identity Odbas.Nat.factorial := fun h => absurd (h 0) (by decide)
theorem anti_identity : ¬ AntiIdentity Odbas.Nat.factorial := fun h => absurd (h 1) (by decide)
theorem constant : ¬ Constant Odbas.Nat.factorial := fun h => absurd (h 0 2) (by decide)
theorem involutive : ¬ Involutive Odbas.Nat.factorial := fun h => absurd (h 0) (by decide)
theorem unipotent : ¬ Unipotent Odbas.Nat.factorial := fun h => absurd (h 0 2) (by decide)
theorem well_defined : WellDefined Odbas.Nat.factorial := by intros; grind
theorem injective : ¬ Injective Odbas.Nat.factorial := fun h => absurd (h 0 1) (by decide)
theorem strictly_increasing : ¬ StrictlyIncreasing Odbas.Nat.factorial :=
  fun h => absurd (h 0 1) (by decide)
theorem decreasing : ¬ Decreasing Odbas.Nat.factorial := fun h => absurd (h 0 2) (by decide)
theorem strictly_decreasing : ¬ StrictlyDecreasing Odbas.Nat.factorial :=
  fun h => absurd (h 0 1) (by decide)
theorem has_fixed_point : HasFixedPoint Odbas.Nat.factorial := ⟨1, rfl⟩
theorem idempotent : ¬ Idempotent Odbas.Nat.factorial := fun h => absurd (h 3) (by decide)

private theorem le_next (n : Nat) : Odbas.Nat.factorial n ≤ Odbas.Nat.factorial (n + 1) :=
  Nat.le_mul_of_pos_left _ n.succ_pos
theorem increasing : Increasing Odbas.Nat.factorial := fun a b h => by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => exact Nat.le_trans ih (le_next _)

end unary.nat.factorial
