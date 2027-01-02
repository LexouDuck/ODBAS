import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Odbas
import Odbas.Symmetries

/-! (ℕ, max) -/

namespace binary.nat.max
open Odbas Odbas.Binary

theorem closed : Closed Nat.max := by intros; grind
theorem left_cancellative : ¬ LeftCancellative Nat.max := fun h => absurd (h 1 0 1) (by decide)
theorem right_cancellative : ¬ RightCancellative Nat.max := fun h => absurd (h 1 0 1) (by decide)
theorem associative : Associative Nat.max := by intros; grind
theorem flexible : Flexible Nat.max := by intros; grind
theorem commutative : Commutative Nat.max := by intros; grind
theorem idempotent : Idempotent Nat.max := by intros; grind
theorem unipotent : ¬ Unipotent Nat.max := fun h => absurd (h 0 1) (by decide)
theorem left_zeropotent : ¬ LeftZeropotent Nat.max := fun h => absurd (h 0 1) (by decide)
theorem right_zeropotent : ¬ RightZeropotent Nat.max := fun h => absurd (h 0 1) (by decide)
theorem well_defined : WellDefined Nat.max := by intros; grind
theorem left_unar : ¬ LeftUnar Nat.max := fun h => absurd (h 0 0 1) (by decide)
theorem right_unar : ¬ RightUnar Nat.max := fun h => absurd (h 0 0 1) (by decide)
theorem left_autodistributive : LeftAutodistributive Nat.max := by intros; grind
theorem right_autodistributive : RightAutodistributive Nat.max := by intros; grind
theorem left_alternative : LeftAlternative Nat.max := by intros; grind
theorem right_alternative : RightAlternative Nat.max := by intros; grind
theorem left_semimedial : LeftSemimedial Nat.max := by intros; grind
theorem right_semimedial : RightSemimedial Nat.max := by intros; grind
theorem medial : Medial Nat.max := by intros; grind
theorem jordan_identity : JordanIdentity Nat.max := by intros; grind

theorem unital : Unital Nat.max :=
  ⟨0, fun a => ⟨Nat.max_zero a, Nat.zero_max a⟩, fun y h => (Nat.max_zero y).symm.trans (h 0).2⟩

theorem left_inversible : ¬ LeftInversible Nat.max := by
  intro ⟨e, n, h⟩
  have ⟨b, (hb : max b 1 = e)⟩ := h 1
  have : max e 0 = 0 := (n 0).2
  omega

theorem left_absorbant : ¬ LeftAbsorbant Nat.max :=
  fun ⟨z, h⟩ => by have : max z (z + 1) = z := h (z + 1); omega

theorem left_divisible : ¬ LeftDivisible Nat.max :=
  fun h => have ⟨x, hx, _⟩ := h 1 0; by have : max x 1 = 0 := hx; omega
theorem left_zero : ¬ LeftZero Nat.max := fun h => absurd (h 0 1) (by decide)
theorem right_zero : ¬ RightZero Nat.max := fun h => absurd (h 1 0) (by decide)
theorem conservative : Conservative Nat.max := by intros; grind
theorem central : ¬ Central Nat.max := fun h => absurd (h 0 0 1) (by decide)
theorem moufang : Moufang Nat.max := by intros; grind

-- Not proved here, though the rules may settle it: left-unital, right-unital, inversible, right-inversible, absorbant, right-absorbant, right-divisible

theorem rigid : Binary.Rigid Nat.max :=
  Symmetries.rigid_max

end binary.nat.max
