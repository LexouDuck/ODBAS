import Mathlib.Basic.Complex.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Odbas.Generic
import Odbas.Symmetries

/-! (ℂ, −) -/

namespace binary.complex.sub
open Odbas

theorem closed : Binary.Closed ((· - ·) : ℂ → ℂ → ℂ) := Generic.sub_closed

theorem left_unital : ¬ Binary.LeftUnital ((· - ·) : ℂ → ℂ → ℂ) :=
  Generic.sub_not_leftUnital (x := 1) (by norm_num)

theorem right_unital : Binary.RightUnital ((· - ·) : ℂ → ℂ → ℂ) := Generic.sub_rightUnital

theorem weakly_inversible : Binary.WeaklyInversible ((· - ·) : ℂ → ℂ → ℂ) :=
  Generic.sub_weaklyInversible

theorem associative : ¬ Binary.Associative ((· - ·) : ℂ → ℂ → ℂ) :=
  Generic.sub_not_associative (x := 1) (by norm_num)

theorem flexible : ¬ Binary.Flexible ((· - ·) : ℂ → ℂ → ℂ) :=
  Generic.sub_not_flexible (x := 1) (by norm_num)

theorem commutative : ¬ Binary.Commutative ((· - ·) : ℂ → ℂ → ℂ) :=
  Generic.sub_not_commutative (x := 1) (by norm_num)

theorem left_absorbant : ¬ Binary.LeftAbsorbant ((· - ·) : ℂ → ℂ → ℂ) :=
  Generic.sub_not_leftAbsorbant one_ne_zero

theorem right_absorbant : ¬ Binary.RightAbsorbant ((· - ·) : ℂ → ℂ → ℂ) :=
  Generic.sub_not_rightAbsorbant one_ne_zero

theorem idempotent : ¬ Binary.Idempotent ((· - ·) : ℂ → ℂ → ℂ) :=
  Generic.sub_not_idempotent one_ne_zero

theorem unipotent : Binary.Unipotent ((· - ·) : ℂ → ℂ → ℂ) := Generic.sub_unipotent

theorem left_zeropotent : ¬ Binary.LeftZeropotent ((· - ·) : ℂ → ℂ → ℂ) :=
  Generic.sub_not_leftZeropotent one_ne_zero

theorem right_zeropotent : ¬ Binary.RightZeropotent ((· - ·) : ℂ → ℂ → ℂ) :=
  Generic.sub_not_rightZeropotent one_ne_zero

theorem well_defined : Binary.WellDefined ((· - ·) : ℂ → ℂ → ℂ) := Generic.sub_wellDefined

theorem left_unar : ¬ Binary.LeftUnar ((· - ·) : ℂ → ℂ → ℂ) :=
  Generic.sub_not_leftUnar one_ne_zero

theorem right_unar : ¬ Binary.RightUnar ((· - ·) : ℂ → ℂ → ℂ) :=
  Generic.sub_not_rightUnar one_ne_zero

theorem left_autodistributive : ¬ Binary.LeftAutodistributive ((· - ·) : ℂ → ℂ → ℂ) :=
  Generic.sub_not_leftAutodistributive one_ne_zero

theorem right_autodistributive : ¬ Binary.RightAutodistributive ((· - ·) : ℂ → ℂ → ℂ) :=
  Generic.sub_not_rightAutodistributive one_ne_zero

theorem left_alternative : ¬ Binary.LeftAlternative ((· - ·) : ℂ → ℂ → ℂ) :=
  Generic.sub_not_leftAlternative (x := 1) (by norm_num)

theorem right_alternative : ¬ Binary.RightAlternative ((· - ·) : ℂ → ℂ → ℂ) :=
  Generic.sub_not_rightAlternative (x := 1) (by norm_num)

theorem medial : Binary.Medial ((· - ·) : ℂ → ℂ → ℂ) := Generic.sub_medial

theorem jordan_identity : Binary.JordanIdentity ((· - ·) : ℂ → ℂ → ℂ) :=
  Generic.sub_jordanIdentity

theorem left_divisible : Binary.LeftDivisible ((· - ·) : ℂ → ℂ → ℂ) := Generic.sub_leftDivisible

theorem right_divisible : Binary.RightDivisible ((· - ·) : ℂ → ℂ → ℂ) :=
  Generic.sub_rightDivisible

theorem left_zero : ¬ Binary.LeftZero ((· - ·) : ℂ → ℂ → ℂ) :=
  fun h => absurd (h 0 1) (by norm_num)

theorem right_zero : ¬ Binary.RightZero ((· - ·) : ℂ → ℂ → ℂ) :=
  fun h => absurd (h 0 1) (by norm_num)

theorem conservative : ¬ Binary.Conservative ((· - ·) : ℂ → ℂ → ℂ) :=
  fun h => absurd (h 0 1) (by norm_num)

theorem uniquely_regular : Binary.UniquelyRegular ((· - ·) : ℂ → ℂ → ℂ) :=
  Generic.sub_uniquelyRegular

theorem power_associative : ¬ Binary.PowerAssociative ((· - ·) : ℂ → ℂ → ℂ) :=
  Generic.sub_not_powerAssociative (x := 1) (by norm_num)

theorem moufang : ¬ Binary.Moufang ((· - ·) : ℂ → ℂ → ℂ) :=
  Generic.sub_not_moufang (x := 1) (by norm_num)

theorem central : ¬ Binary.Central ((· - ·) : ℂ → ℂ → ℂ) :=
  fun h => absurd (h 0 0 1) (by norm_num)

theorem left_involutory : Binary.LeftInvolutory ((· - ·) : ℂ → ℂ → ℂ) :=
  fun a b => sub_sub_cancel a b

theorem rigid : ¬ Binary.Rigid ((· - ·) : ℂ → ℂ → ℂ) :=
  Symmetries.not_rigid (-·) neg_neg (fun a b => by show -(a - b) = -a - -b; rw [neg_sub_neg, neg_sub]) (a := 1) (by norm_num)

end binary.complex.sub
