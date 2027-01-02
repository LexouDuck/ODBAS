import Mathlib.Tactic.NormNum
import Odbas
import Odbas.Generic
import Odbas.Radicable
import Odbas.Torsion

/-! (ℤ, +) -/

namespace binary.int.add
open Odbas Odbas.Binary

theorem closed : Closed Int.add := fun _ _ => ⟨_, rfl⟩
theorem left_cancellative : LeftCancellative Int.add := by intros; grind
theorem right_cancellative : RightCancellative Int.add := by intros; grind
theorem associative : Associative Int.add := by intros; grind
theorem flexible : Flexible Int.add := by intros; grind
theorem commutative : Commutative Int.add := by intros; grind
theorem idempotent : ¬ Idempotent Int.add := fun h => absurd (h 1) (by decide)
theorem unipotent : ¬ Unipotent Int.add := fun h => absurd (h 0 1) (by decide)
theorem left_zeropotent : ¬ LeftZeropotent Int.add := fun h => absurd (h 0 1) (by decide)
theorem right_zeropotent : ¬ RightZeropotent Int.add := fun h => absurd (h 0 1) (by decide)
theorem well_defined : WellDefined Int.add := by intros; grind
theorem left_unar : ¬ LeftUnar Int.add := fun h => absurd (h 0 0 1) (by decide)
theorem right_unar : ¬ RightUnar Int.add := fun h => absurd (h 0 0 1) (by decide)
theorem left_autodistributive : ¬ LeftAutodistributive Int.add :=
  fun h => absurd (h 1 0 0) (by decide)
theorem right_autodistributive : ¬ RightAutodistributive Int.add :=
  fun h => absurd (h 1 0 0) (by decide)
theorem left_alternative : LeftAlternative Int.add := by intros; grind
theorem right_alternative : RightAlternative Int.add := by intros; grind
theorem left_semimedial : LeftSemimedial Int.add := by intros; grind
theorem right_semimedial : RightSemimedial Int.add := by intros; grind
theorem medial : Medial Int.add := by intros; grind
theorem jordan_identity : JordanIdentity Int.add := by intros; grind

theorem unital : Unital Int.add :=
  ⟨0, fun a => ⟨Int.add_zero a, Int.zero_add a⟩, fun y h => (Int.add_zero y).symm.trans (h 0).2⟩

theorem inversible : Inversible Int.add :=
  ⟨0, fun a => ⟨Int.add_zero a, Int.zero_add a⟩, fun a => ⟨-a, Int.add_right_neg a, Int.add_left_neg a⟩⟩

theorem left_absorbant : ¬ LeftAbsorbant Int.add :=
  fun ⟨z, h⟩ => by have : z + 1 = z := h 1; omega
theorem left_zero : ¬ LeftZero Int.add := fun h => absurd (h 0 1) (by decide)
theorem right_zero : ¬ RightZero Int.add := fun h => absurd (h 1 0) (by decide)
theorem conservative : ¬ Conservative Int.add := fun h => absurd (h 1 1) (by decide)

theorem periodic : ¬ Binary.Periodic Int.add := Generic.add_not_periodic (x := 1) fun n => by
    rw [nsmul_eq_mul, mul_one]; exact Nat.cast_ne_zero.mpr n.succ_ne_zero

theorem central : ¬ Binary.Central Int.add := fun h => absurd (h 0 0 1) (by norm_num)

-- Not proved here, though the rules may settle it: left-unital, right-unital, left-inversible, right-inversible, absorbant, right-absorbant, left-divisible, right-divisible

theorem torsion_free : Binary.TorsionFree Int.add :=
  Torsion.number (G := ℤ)

theorem radicable : ¬ Binary.Radicable Int.add :=
  Radicable.not_square (a := 1) fun x h => by have h : x + x = 1 := h; omega

end binary.int.add
