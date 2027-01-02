import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Odbas
import Odbas.Generic
import Odbas.Radicable
import Odbas.Symmetries
import Odbas.Torsion

/-! (ℤ, ×) -/

namespace binary.int.mul
open Odbas Odbas.Binary

theorem closed : Closed Int.mul := by intros; grind
theorem left_cancellative : ¬ LeftCancellative Int.mul := fun h => absurd (h 0 0 1) (by decide)
theorem right_cancellative : ¬ RightCancellative Int.mul := fun h => absurd (h 0 0 1) (by decide)
theorem associative : Associative Int.mul := by intros; grind
theorem flexible : Flexible Int.mul := by intros; grind
theorem commutative : Commutative Int.mul := by intros; grind
theorem idempotent : ¬ Idempotent Int.mul := fun h => absurd (h 2) (by decide)
theorem unipotent : ¬ Unipotent Int.mul := fun h => absurd (h 0 1) (by decide)
theorem left_zeropotent : ¬ LeftZeropotent Int.mul := fun h => absurd (h 1 0) (by decide)
theorem right_zeropotent : ¬ RightZeropotent Int.mul := fun h => absurd (h 1 0) (by decide)
theorem well_defined : WellDefined Int.mul := by intros; grind
theorem left_unar : ¬ LeftUnar Int.mul := fun h => absurd (h 1 0 1) (by decide)
theorem right_unar : ¬ RightUnar Int.mul := fun h => absurd (h 1 0 1) (by decide)
theorem left_autodistributive : ¬ LeftAutodistributive Int.mul :=
  fun h => absurd (h 2 1 1) (by decide)
theorem right_autodistributive : ¬ RightAutodistributive Int.mul :=
  fun h => absurd (h 2 1 1) (by decide)
theorem left_alternative : LeftAlternative Int.mul := by intros; grind
theorem right_alternative : RightAlternative Int.mul := by intros; grind
theorem left_semimedial : LeftSemimedial Int.mul := by intros; grind
theorem right_semimedial : RightSemimedial Int.mul := by intros; grind
theorem medial : Medial Int.mul := by intros; grind
theorem jordan_identity : JordanIdentity Int.mul := by intros; grind

theorem right_cancellative_except : Binary.Except.RightCancellative Int.mul 0 :=
  fun _ _ _ h _ _ e =>
  Int.eq_of_mul_eq_mul_right h e

theorem left_cancellative_except : Binary.Except.LeftCancellative Int.mul 0 :=
  fun _ _ _ h _ _ e =>
  Int.eq_of_mul_eq_mul_left h e

theorem unital : Unital Int.mul :=
  ⟨1, fun a => ⟨Int.mul_one a, Int.one_mul a⟩, fun y h => (Int.mul_one y).symm.trans (h 1).2⟩

theorem left_inversible : ¬ LeftInversible Int.mul := by
  intro ⟨e, n, h⟩
  have ⟨b, hb⟩ := h 0
  have e0 : e = 0 := hb.symm.trans (Int.mul_zero b)
  subst e0
  exact absurd (n 1).1 (by decide)

theorem absorbant : Absorbant Int.mul := ⟨0, fun a => ⟨Int.mul_zero a, Int.zero_mul a⟩⟩

theorem left_divisible : ¬ LeftDivisible Int.mul :=
  fun h => have ⟨x, hx, _⟩ := h 0 1; absurd ((Int.mul_zero x).symm.trans hx) (by decide)
theorem left_zero : ¬ LeftZero Int.mul := fun h => absurd (h 1 0) (by decide)
theorem right_zero : ¬ RightZero Int.mul := fun h => absurd (h 0 1) (by decide)
theorem conservative : ¬ Conservative Int.mul := fun h => absurd (h 2 2) (by decide)

theorem regular : ¬ Binary.Regular Int.mul := fun h => by
  have ⟨x, hx⟩ := h 2
  have : 2 * x * 2 = 2 := hx
  omega

theorem central : ¬ Binary.Central Int.mul := fun h => absurd (h 0 1) (by norm_num)

-- Not proved here, though the rules may settle it: left-unital, right-unital, inversible, right-inversible, left-absorbant, right-absorbant, right-divisible

theorem torsion_free : ¬ Binary.TorsionFree Int.mul :=
  Torsion.minus (R := ℤ) (by norm_num)

theorem radicable : ¬ Binary.Radicable Int.mul :=
  Radicable.not_minus

theorem rigid : ¬ Binary.Rigid Int.mul :=
  Symmetries.int_mul

end binary.int.mul
