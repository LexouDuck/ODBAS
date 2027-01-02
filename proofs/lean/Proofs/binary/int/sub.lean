import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Odbas
import Odbas.Generic
import Odbas.Symmetries

/-! (ℤ, −) -/

namespace binary.int.sub
open Odbas Odbas.Binary

theorem closed : Closed Int.sub := fun _ _ => ⟨_, rfl⟩
theorem left_cancellative : LeftCancellative Int.sub := by intros; grind
theorem right_cancellative : RightCancellative Int.sub := by intros; grind
theorem associative : ¬ Associative Int.sub := fun h => absurd (h 0 0 1) (by decide)
theorem flexible : ¬ Flexible Int.sub := fun h => absurd (h 1 0) (by decide)
theorem commutative : ¬ Commutative Int.sub := fun h => absurd (h 0 1) (by decide)
theorem idempotent : ¬ Idempotent Int.sub := fun h => absurd (h 1) (by decide)
theorem unipotent : Unipotent Int.sub := by intros; grind
theorem left_zeropotent : ¬ LeftZeropotent Int.sub := fun h => absurd (h 0 1) (by decide)
theorem right_zeropotent : ¬ RightZeropotent Int.sub := fun h => absurd (h 0 1) (by decide)
theorem well_defined : WellDefined Int.sub := by intros; grind
theorem left_unar : ¬ LeftUnar Int.sub := fun h => absurd (h 0 0 1) (by decide)
theorem right_unar : ¬ RightUnar Int.sub := fun h => absurd (h 0 0 1) (by decide)
theorem left_autodistributive : ¬ LeftAutodistributive Int.sub :=
  fun h => absurd (h 1 0 0) (by decide)
theorem right_autodistributive : ¬ RightAutodistributive Int.sub :=
  fun h => absurd (h 1 0 0) (by decide)
theorem left_alternative : ¬ LeftAlternative Int.sub := fun h => absurd (h 0 1) (by decide)
theorem right_alternative : ¬ RightAlternative Int.sub := fun h => absurd (h 1 0) (by decide)
theorem left_semimedial : LeftSemimedial Int.sub := by intros; grind
theorem right_semimedial : RightSemimedial Int.sub := by intros; grind
theorem medial : Medial Int.sub := by intros; grind
theorem jordan_identity : JordanIdentity Int.sub := by intros; grind

theorem left_unital : ¬ LeftUnital Int.sub := fun ⟨e, h, _⟩ => by
  have h₀ : e - 0 = 0 := h 0
  have h₁ : e - 1 = 1 := h 1
  omega

theorem right_unital : RightUnital Int.sub :=
  ⟨0, Int.sub_zero, fun y h => by have : 0 - y = 0 := h 0; omega⟩

theorem weakly_inversible : WeaklyInversible Int.sub :=
  ⟨0, .inr Int.sub_zero, fun a => ⟨a, Int.sub_self a, Int.sub_self a⟩⟩

theorem left_absorbant : ¬ LeftAbsorbant Int.sub :=
  fun ⟨z, h⟩ => by have : z - 1 = z := h 1; omega

theorem right_absorbant : ¬ RightAbsorbant Int.sub := fun ⟨z, h⟩ => by
  have h₀ : 0 - z = z := h 0
  have h₁ : 1 - z = z := h 1
  omega

theorem left_divisible : LeftDivisible Int.sub :=
  fun a b => ⟨b + a, Int.add_sub_cancel b a, fun y (h : y - a = b) => by omega⟩

theorem right_divisible : RightDivisible Int.sub :=
  fun a b => ⟨a - b, Int.sub_sub_self a b, fun y (h : a - y = b) => by omega⟩
theorem left_zero : ¬ LeftZero Int.sub := fun h => absurd (h 0 1) (by decide)
theorem right_zero : ¬ RightZero Int.sub := fun h => absurd (h 0 1) (by decide)
theorem conservative : ¬ Conservative Int.sub := fun h => absurd (h 0 1) (by decide)

theorem uniquely_regular : Binary.UniquelyRegular Int.sub :=
  Generic.sub_uniquelyRegular (G := Int)

theorem power_associative : ¬ Binary.PowerAssociative Int.sub :=
  fun h => absurd (h 1 0 1) (by decide)

theorem moufang : ¬ Binary.Moufang Int.sub := fun h => absurd (h 1 0 0) (by decide)

-- Not proved here, though the rules may settle it: unital, left-inversible, right-inversible, absorbant

theorem left_involutory : Binary.LeftInvolutory Int.sub :=
  fun a b => sub_sub_cancel a b

theorem rigid : ¬ Binary.Rigid Int.sub :=
  Symmetries.not_rigid Int.neg Int.neg_neg (fun a b => by show -(a - b) = -a - -b; omega) (a := 1) (by decide)

end binary.int.sub
