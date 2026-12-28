import Odbas

/-! (ℕ, S) -/

namespace unary.nat.succ
open Odbas Odbas.Unary

theorem closed : Closed Nat.succ := by intros; grind
theorem has_fixed_point : ¬ HasFixedPoint Nat.succ := by grind
theorem identity : ¬ Identity Nat.succ := by grind
theorem anti_identity : AntiIdentity Nat.succ := by intros; grind
theorem involutive : ¬ Involutive Nat.succ := by grind
theorem idempotent : ¬ Idempotent Nat.succ := by grind
theorem unipotent : ¬ Unipotent Nat.succ := fun h => absurd (h 0 1) (by decide)
theorem well_defined : WellDefined Nat.succ := by intros; grind
theorem injective : Injective Nat.succ := by intros; grind
theorem increasing : Increasing Nat.succ := by intros; grind
theorem strictly_increasing : StrictlyIncreasing Nat.succ := by intros; grind
theorem decreasing : ¬ Decreasing Nat.succ := fun h => absurd (h 0 1) (by decide)
theorem strictly_decreasing : ¬ StrictlyDecreasing Nat.succ := fun h => absurd (h 0 1) (by decide)
theorem constant : ¬ Constant Nat.succ := fun h => absurd (h 0 1) (by decide)

-- Not proved here, though the rules may settle it: surjective

end unary.nat.succ
