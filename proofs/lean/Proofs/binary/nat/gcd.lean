import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Odbas
import Odbas.Symmetries

/-! (ℕ, gcd) -/

namespace binary.nat.gcd
open Odbas Odbas.Binary

theorem closed : Closed Nat.gcd := by intros; grind
theorem left_cancellative : ¬ LeftCancellative Nat.gcd := fun h => absurd (h 1 0 1) (by decide)
theorem right_cancellative : ¬ RightCancellative Nat.gcd := fun h => absurd (h 1 0 1) (by decide)
theorem associative : Associative Nat.gcd := by intros; grind
theorem flexible : Flexible Nat.gcd := by intros; grind
theorem commutative : Commutative Nat.gcd := by intros; grind
theorem idempotent : Idempotent Nat.gcd := by intros; grind
theorem unipotent : ¬ Unipotent Nat.gcd := fun h => absurd (h 0 1) (by decide)
theorem left_zeropotent : ¬ LeftZeropotent Nat.gcd := fun h => absurd (h 0 1) (by decide)
theorem right_zeropotent : ¬ RightZeropotent Nat.gcd := fun h => absurd (h 0 1) (by decide)
theorem well_defined : WellDefined Nat.gcd := by intros; grind
theorem left_unar : ¬ LeftUnar Nat.gcd := fun h => absurd (h 0 0 1) (by decide)
theorem right_unar : ¬ RightUnar Nat.gcd := fun h => absurd (h 0 0 1) (by decide)
theorem left_autodistributive : LeftAutodistributive Nat.gcd := by intros; grind
theorem right_autodistributive : RightAutodistributive Nat.gcd := by intros; grind
theorem left_alternative : LeftAlternative Nat.gcd := by intros; grind
theorem right_alternative : RightAlternative Nat.gcd := by intros; grind
theorem left_semimedial : LeftSemimedial Nat.gcd := by intros; grind
theorem right_semimedial : RightSemimedial Nat.gcd := by intros; grind
theorem medial : Medial Nat.gcd := by intros; grind
theorem jordan_identity : JordanIdentity Nat.gcd := by intros; grind

theorem unital : Unital Nat.gcd :=
  ⟨0, fun a => ⟨Nat.gcd_zero_right a, Nat.gcd_zero_left a⟩, fun y h => (Nat.gcd_zero_right y).symm.trans (h 0).2⟩

theorem left_inversible : ¬ LeftInversible Nat.gcd := by
  intro ⟨e, n, h⟩
  have ⟨b, hb⟩ := h 1
  have e1 : e = 1 := hb.symm.trans (Nat.gcd_one_right b)
  subst e1
  exact absurd (n 0).1 (by decide)

theorem absorbant : Absorbant Nat.gcd := ⟨1, fun a => ⟨Nat.gcd_one_right a, Nat.gcd_one_left a⟩⟩

theorem left_divisible : ¬ LeftDivisible Nat.gcd :=
  fun h => have ⟨x, hx, _⟩ := h 1 0; absurd ((Nat.gcd_one_right x).symm.trans hx) (by decide)
theorem left_zero : ¬ LeftZero Nat.gcd := fun h => absurd (h 0 1) (by decide)
theorem right_zero : ¬ RightZero Nat.gcd := fun h => absurd (h 1 0) (by decide)
theorem conservative : ¬ Conservative Nat.gcd := fun h => absurd (h 4 6) (by decide)
theorem central : ¬ Central Nat.gcd := fun h => absurd (h 0 0 1) (by decide)
theorem moufang : Moufang Nat.gcd := by intros; grind

-- Not proved here, though the rules may settle it: left-unital, right-unital, inversible, right-inversible, left-absorbant, right-absorbant, right-divisible

theorem rigid : ¬ Binary.Rigid Nat.gcd :=
  Symmetries.nat_gcd

end binary.nat.gcd
