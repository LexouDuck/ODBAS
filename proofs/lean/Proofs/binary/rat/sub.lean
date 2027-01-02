import Mathlib.Algebra.Field.Rat
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Odbas.Generic
import Odbas.Symmetries

/-! (ℚ, −) -/

namespace binary.rat.sub
open Odbas

theorem closed : Binary.Closed ((· - ·) : ℚ → ℚ → ℚ) := Generic.sub_closed

theorem left_unital : ¬ Binary.LeftUnital ((· - ·) : ℚ → ℚ → ℚ) :=
  Generic.sub_not_leftUnital (x := 1) (by norm_num)

theorem right_unital : Binary.RightUnital ((· - ·) : ℚ → ℚ → ℚ) := Generic.sub_rightUnital

theorem weakly_inversible : Binary.WeaklyInversible ((· - ·) : ℚ → ℚ → ℚ) :=
  Generic.sub_weaklyInversible

theorem associative : ¬ Binary.Associative ((· - ·) : ℚ → ℚ → ℚ) :=
  Generic.sub_not_associative (x := 1) (by norm_num)

theorem flexible : ¬ Binary.Flexible ((· - ·) : ℚ → ℚ → ℚ) :=
  Generic.sub_not_flexible (x := 1) (by norm_num)

theorem commutative : ¬ Binary.Commutative ((· - ·) : ℚ → ℚ → ℚ) :=
  Generic.sub_not_commutative (x := 1) (by norm_num)

theorem left_absorbant : ¬ Binary.LeftAbsorbant ((· - ·) : ℚ → ℚ → ℚ) :=
  Generic.sub_not_leftAbsorbant one_ne_zero

theorem right_absorbant : ¬ Binary.RightAbsorbant ((· - ·) : ℚ → ℚ → ℚ) :=
  Generic.sub_not_rightAbsorbant one_ne_zero

theorem idempotent : ¬ Binary.Idempotent ((· - ·) : ℚ → ℚ → ℚ) :=
  Generic.sub_not_idempotent one_ne_zero

theorem unipotent : Binary.Unipotent ((· - ·) : ℚ → ℚ → ℚ) := Generic.sub_unipotent

theorem left_zeropotent : ¬ Binary.LeftZeropotent ((· - ·) : ℚ → ℚ → ℚ) :=
  Generic.sub_not_leftZeropotent one_ne_zero

theorem right_zeropotent : ¬ Binary.RightZeropotent ((· - ·) : ℚ → ℚ → ℚ) :=
  Generic.sub_not_rightZeropotent one_ne_zero

theorem well_defined : Binary.WellDefined ((· - ·) : ℚ → ℚ → ℚ) := Generic.sub_wellDefined

theorem left_unar : ¬ Binary.LeftUnar ((· - ·) : ℚ → ℚ → ℚ) :=
  Generic.sub_not_leftUnar one_ne_zero

theorem right_unar : ¬ Binary.RightUnar ((· - ·) : ℚ → ℚ → ℚ) :=
  Generic.sub_not_rightUnar one_ne_zero

theorem left_autodistributive : ¬ Binary.LeftAutodistributive ((· - ·) : ℚ → ℚ → ℚ) :=
  Generic.sub_not_leftAutodistributive one_ne_zero

theorem right_autodistributive : ¬ Binary.RightAutodistributive ((· - ·) : ℚ → ℚ → ℚ) :=
  Generic.sub_not_rightAutodistributive one_ne_zero

theorem left_alternative : ¬ Binary.LeftAlternative ((· - ·) : ℚ → ℚ → ℚ) :=
  Generic.sub_not_leftAlternative (x := 1) (by norm_num)

theorem right_alternative : ¬ Binary.RightAlternative ((· - ·) : ℚ → ℚ → ℚ) :=
  Generic.sub_not_rightAlternative (x := 1) (by norm_num)

theorem medial : Binary.Medial ((· - ·) : ℚ → ℚ → ℚ) := Generic.sub_medial

theorem jordan_identity : Binary.JordanIdentity ((· - ·) : ℚ → ℚ → ℚ) :=
  Generic.sub_jordanIdentity

theorem left_divisible : Binary.LeftDivisible ((· - ·) : ℚ → ℚ → ℚ) := Generic.sub_leftDivisible

theorem right_divisible : Binary.RightDivisible ((· - ·) : ℚ → ℚ → ℚ) :=
  Generic.sub_rightDivisible

theorem left_zero : ¬ Binary.LeftZero ((· - ·) : ℚ → ℚ → ℚ) :=
  fun h => absurd (h 0 1) (by norm_num)

theorem right_zero : ¬ Binary.RightZero ((· - ·) : ℚ → ℚ → ℚ) :=
  fun h => absurd (h 0 1) (by norm_num)

theorem conservative : ¬ Binary.Conservative ((· - ·) : ℚ → ℚ → ℚ) :=
  fun h => absurd (h 0 1) (by norm_num)

theorem uniquely_regular : Binary.UniquelyRegular ((· - ·) : ℚ → ℚ → ℚ) :=
  Generic.sub_uniquelyRegular

theorem power_associative : ¬ Binary.PowerAssociative ((· - ·) : ℚ → ℚ → ℚ) :=
  Generic.sub_not_powerAssociative (x := 1) (by norm_num)

theorem moufang : ¬ Binary.Moufang ((· - ·) : ℚ → ℚ → ℚ) :=
  Generic.sub_not_moufang (x := 1) (by norm_num)

theorem central : ¬ Binary.Central ((· - ·) : ℚ → ℚ → ℚ) :=
  fun h => absurd (h 0 0 1) (by norm_num)

theorem left_involutory : Binary.LeftInvolutory ((· - ·) : ℚ → ℚ → ℚ) :=
  fun a b => sub_sub_cancel a b

theorem rigid : ¬ Binary.Rigid ((· - ·) : ℚ → ℚ → ℚ) :=
  Symmetries.not_rigid (-·) neg_neg (fun a b => by show -(a - b) = -a - -b; rw [neg_sub_neg, neg_sub]) (a := 1) (by norm_num)

end binary.rat.sub
