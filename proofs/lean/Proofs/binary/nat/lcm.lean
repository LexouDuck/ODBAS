import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Odbas
import Odbas.Symmetries

/-! (ℕ, lcm) -/

namespace binary.nat.lcm
open Odbas Odbas.Binary

theorem closed : Closed Nat.lcm := by intros; grind
theorem left_cancellative : ¬ LeftCancellative Nat.lcm := fun h => absurd (h 0 0 1) (by decide)
theorem right_cancellative : ¬ RightCancellative Nat.lcm := fun h => absurd (h 0 0 1) (by decide)
theorem associative : Associative Nat.lcm := by intros; grind
theorem flexible : Flexible Nat.lcm := by intros; grind
theorem commutative : Commutative Nat.lcm := by intros; grind
theorem idempotent : Idempotent Nat.lcm := by intros; grind
theorem unipotent : ¬ Unipotent Nat.lcm := fun h => absurd (h 0 1) (by decide)
theorem left_zeropotent : ¬ LeftZeropotent Nat.lcm := fun h => absurd (h 1 0) (by decide)
theorem right_zeropotent : ¬ RightZeropotent Nat.lcm := fun h => absurd (h 1 0) (by decide)
theorem well_defined : WellDefined Nat.lcm := by intros; grind
theorem left_unar : ¬ LeftUnar Nat.lcm := fun h => absurd (h 1 0 1) (by decide)
theorem right_unar : ¬ RightUnar Nat.lcm := fun h => absurd (h 1 0 1) (by decide)
theorem left_autodistributive : LeftAutodistributive Nat.lcm := by intros; grind
theorem right_autodistributive : RightAutodistributive Nat.lcm := by intros; grind
theorem left_alternative : LeftAlternative Nat.lcm := by intros; grind
theorem right_alternative : RightAlternative Nat.lcm := by intros; grind
theorem left_semimedial : LeftSemimedial Nat.lcm := by intros; grind
theorem right_semimedial : RightSemimedial Nat.lcm := by intros; grind
theorem medial : Medial Nat.lcm := by intros; grind
theorem jordan_identity : JordanIdentity Nat.lcm := by intros; grind

theorem unital : Unital Nat.lcm :=
  ⟨1, fun a => ⟨Nat.lcm_one_right a, Nat.lcm_one_left a⟩, fun y h => (Nat.lcm_one_right y).symm.trans (h 1).2⟩

theorem left_inversible : ¬ LeftInversible Nat.lcm := by
  intro ⟨e, n, h⟩
  have ⟨b, hb⟩ := h 0
  have e0 : e = 0 := hb.symm.trans (Nat.lcm_zero_right b)
  subst e0
  exact absurd (n 1).1 (by decide)

theorem absorbant : Absorbant Nat.lcm := ⟨0, fun a => ⟨Nat.lcm_zero_right a, Nat.lcm_zero_left a⟩⟩

theorem left_divisible : ¬ LeftDivisible Nat.lcm :=
  fun h => have ⟨x, hx, _⟩ := h 0 1; absurd ((Nat.lcm_zero_right x).symm.trans hx) (by decide)
theorem left_zero : ¬ LeftZero Nat.lcm := fun h => absurd (h 1 0) (by decide)
theorem right_zero : ¬ RightZero Nat.lcm := fun h => absurd (h 0 1) (by decide)
theorem conservative : ¬ Conservative Nat.lcm := fun h => absurd (h 2 3) (by decide)
theorem central : ¬ Central Nat.lcm := fun h => absurd (h 0 1 0) (by decide)
theorem moufang : Moufang Nat.lcm := by intros; grind

-- Not proved here, though the rules may settle it: left-unital, right-unital, inversible, right-inversible, left-absorbant, right-absorbant, right-divisible

theorem rigid : ¬ Binary.Rigid Nat.lcm :=
  Symmetries.nat_lcm

end binary.nat.lcm
