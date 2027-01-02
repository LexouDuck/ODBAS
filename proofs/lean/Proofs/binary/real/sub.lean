import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Odbas.Generic
import Odbas.Symmetries

/-! (ℝ, −) -/

namespace binary.real.sub
open Odbas

theorem closed : Binary.Closed ((· - ·) : ℝ → ℝ → ℝ) := Generic.sub_closed

theorem left_unital : ¬ Binary.LeftUnital ((· - ·) : ℝ → ℝ → ℝ) :=
  Generic.sub_not_leftUnital (x := 1) (by norm_num)

theorem right_unital : Binary.RightUnital ((· - ·) : ℝ → ℝ → ℝ) := Generic.sub_rightUnital

theorem weakly_inversible : Binary.WeaklyInversible ((· - ·) : ℝ → ℝ → ℝ) :=
  Generic.sub_weaklyInversible

theorem associative : ¬ Binary.Associative ((· - ·) : ℝ → ℝ → ℝ) :=
  Generic.sub_not_associative (x := 1) (by norm_num)

theorem flexible : ¬ Binary.Flexible ((· - ·) : ℝ → ℝ → ℝ) :=
  Generic.sub_not_flexible (x := 1) (by norm_num)

theorem commutative : ¬ Binary.Commutative ((· - ·) : ℝ → ℝ → ℝ) :=
  Generic.sub_not_commutative (x := 1) (by norm_num)

theorem left_absorbant : ¬ Binary.LeftAbsorbant ((· - ·) : ℝ → ℝ → ℝ) :=
  Generic.sub_not_leftAbsorbant one_ne_zero

theorem right_absorbant : ¬ Binary.RightAbsorbant ((· - ·) : ℝ → ℝ → ℝ) :=
  Generic.sub_not_rightAbsorbant one_ne_zero

theorem idempotent : ¬ Binary.Idempotent ((· - ·) : ℝ → ℝ → ℝ) :=
  Generic.sub_not_idempotent one_ne_zero

theorem unipotent : Binary.Unipotent ((· - ·) : ℝ → ℝ → ℝ) := Generic.sub_unipotent

theorem left_zeropotent : ¬ Binary.LeftZeropotent ((· - ·) : ℝ → ℝ → ℝ) :=
  Generic.sub_not_leftZeropotent one_ne_zero

theorem right_zeropotent : ¬ Binary.RightZeropotent ((· - ·) : ℝ → ℝ → ℝ) :=
  Generic.sub_not_rightZeropotent one_ne_zero

theorem well_defined : Binary.WellDefined ((· - ·) : ℝ → ℝ → ℝ) := Generic.sub_wellDefined

theorem left_unar : ¬ Binary.LeftUnar ((· - ·) : ℝ → ℝ → ℝ) :=
  Generic.sub_not_leftUnar one_ne_zero

theorem right_unar : ¬ Binary.RightUnar ((· - ·) : ℝ → ℝ → ℝ) :=
  Generic.sub_not_rightUnar one_ne_zero

theorem left_autodistributive : ¬ Binary.LeftAutodistributive ((· - ·) : ℝ → ℝ → ℝ) :=
  Generic.sub_not_leftAutodistributive one_ne_zero

theorem right_autodistributive : ¬ Binary.RightAutodistributive ((· - ·) : ℝ → ℝ → ℝ) :=
  Generic.sub_not_rightAutodistributive one_ne_zero

theorem left_alternative : ¬ Binary.LeftAlternative ((· - ·) : ℝ → ℝ → ℝ) :=
  Generic.sub_not_leftAlternative (x := 1) (by norm_num)

theorem right_alternative : ¬ Binary.RightAlternative ((· - ·) : ℝ → ℝ → ℝ) :=
  Generic.sub_not_rightAlternative (x := 1) (by norm_num)

theorem medial : Binary.Medial ((· - ·) : ℝ → ℝ → ℝ) := Generic.sub_medial

theorem jordan_identity : Binary.JordanIdentity ((· - ·) : ℝ → ℝ → ℝ) :=
  Generic.sub_jordanIdentity

theorem left_divisible : Binary.LeftDivisible ((· - ·) : ℝ → ℝ → ℝ) := Generic.sub_leftDivisible

theorem right_divisible : Binary.RightDivisible ((· - ·) : ℝ → ℝ → ℝ) :=
  Generic.sub_rightDivisible

theorem left_zero : ¬ Binary.LeftZero ((· - ·) : ℝ → ℝ → ℝ) :=
  fun h => absurd (h 0 1) (by norm_num)

theorem right_zero : ¬ Binary.RightZero ((· - ·) : ℝ → ℝ → ℝ) :=
  fun h => absurd (h 0 1) (by norm_num)

theorem conservative : ¬ Binary.Conservative ((· - ·) : ℝ → ℝ → ℝ) :=
  fun h => absurd (h 0 1) (by norm_num)

theorem uniquely_regular : Binary.UniquelyRegular ((· - ·) : ℝ → ℝ → ℝ) :=
  Generic.sub_uniquelyRegular

theorem power_associative : ¬ Binary.PowerAssociative ((· - ·) : ℝ → ℝ → ℝ) :=
  Generic.sub_not_powerAssociative (x := 1) (by norm_num)

theorem moufang : ¬ Binary.Moufang ((· - ·) : ℝ → ℝ → ℝ) :=
  Generic.sub_not_moufang (x := 1) (by norm_num)

theorem central : ¬ Binary.Central ((· - ·) : ℝ → ℝ → ℝ) :=
  fun h => absurd (h 0 0 1) (by norm_num)

theorem left_involutory : Binary.LeftInvolutory ((· - ·) : ℝ → ℝ → ℝ) :=
  fun a b => sub_sub_cancel a b

theorem rigid : ¬ Binary.Rigid ((· - ·) : ℝ → ℝ → ℝ) :=
  Symmetries.not_rigid (-·) neg_neg (fun a b => by show -(a - b) = -a - -b; rw [neg_sub_neg, neg_sub]) (a := 1) (by norm_num)

end binary.real.sub
