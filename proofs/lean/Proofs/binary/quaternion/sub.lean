import Mathlib.Algebra.Quaternion
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Odbas.Generic
import Odbas.Symmetries

/-! (ℍ, −) -/

namespace binary.quaternion.sub
open Odbas

theorem closed : Binary.Closed ((· - ·) : Quaternion ℝ → Quaternion ℝ → Quaternion ℝ) :=
  Generic.sub_closed

theorem left_unital :
    ¬ Binary.LeftUnital ((· - ·) : Quaternion ℝ → Quaternion ℝ → Quaternion ℝ) :=
  Generic.sub_not_leftUnital (x := 1) fun h => absurd (congrArg QuaternionAlgebra.re h) (by norm_num)

theorem right_unital :
    Binary.RightUnital ((· - ·) : Quaternion ℝ → Quaternion ℝ → Quaternion ℝ) :=
  Generic.sub_rightUnital

theorem weakly_inversible : Binary.WeaklyInversible ((· - ·) : Quaternion ℝ → Quaternion ℝ → Quaternion ℝ) :=
  Generic.sub_weaklyInversible

theorem associative :
    ¬ Binary.Associative ((· - ·) : Quaternion ℝ → Quaternion ℝ → Quaternion ℝ) :=
  Generic.sub_not_associative (x := 1) fun h => absurd (congrArg QuaternionAlgebra.re h) (by norm_num)

theorem flexible : ¬ Binary.Flexible ((· - ·) : Quaternion ℝ → Quaternion ℝ → Quaternion ℝ) :=
  Generic.sub_not_flexible (x := 1) fun h => absurd (congrArg QuaternionAlgebra.re h) (by norm_num)

theorem commutative :
    ¬ Binary.Commutative ((· - ·) : Quaternion ℝ → Quaternion ℝ → Quaternion ℝ) :=
  Generic.sub_not_commutative (x := 1) fun h => absurd (congrArg QuaternionAlgebra.re h) (by norm_num)

theorem left_absorbant :
    ¬ Binary.LeftAbsorbant ((· - ·) : Quaternion ℝ → Quaternion ℝ → Quaternion ℝ) :=
  Generic.sub_not_leftAbsorbant one_ne_zero

theorem right_absorbant :
    ¬ Binary.RightAbsorbant ((· - ·) : Quaternion ℝ → Quaternion ℝ → Quaternion ℝ) :=
  Generic.sub_not_rightAbsorbant one_ne_zero

theorem idempotent : ¬ Binary.Idempotent ((· - ·) : Quaternion ℝ → Quaternion ℝ → Quaternion ℝ) :=
  Generic.sub_not_idempotent one_ne_zero

theorem unipotent : Binary.Unipotent ((· - ·) : Quaternion ℝ → Quaternion ℝ → Quaternion ℝ) :=
  Generic.sub_unipotent

theorem left_zeropotent :
    ¬ Binary.LeftZeropotent ((· - ·) : Quaternion ℝ → Quaternion ℝ → Quaternion ℝ) :=
  Generic.sub_not_leftZeropotent one_ne_zero

theorem right_zeropotent :
    ¬ Binary.RightZeropotent ((· - ·) : Quaternion ℝ → Quaternion ℝ → Quaternion ℝ) :=
  Generic.sub_not_rightZeropotent one_ne_zero

theorem well_defined :
    Binary.WellDefined ((· - ·) : Quaternion ℝ → Quaternion ℝ → Quaternion ℝ) :=
  Generic.sub_wellDefined

theorem left_unar : ¬ Binary.LeftUnar ((· - ·) : Quaternion ℝ → Quaternion ℝ → Quaternion ℝ) :=
  Generic.sub_not_leftUnar one_ne_zero

theorem right_unar : ¬ Binary.RightUnar ((· - ·) : Quaternion ℝ → Quaternion ℝ → Quaternion ℝ) :=
  Generic.sub_not_rightUnar one_ne_zero

theorem left_autodistributive :
    ¬ Binary.LeftAutodistributive ((· - ·) : Quaternion ℝ → Quaternion ℝ → Quaternion ℝ) :=
  Generic.sub_not_leftAutodistributive one_ne_zero

theorem right_autodistributive :
    ¬ Binary.RightAutodistributive ((· - ·) : Quaternion ℝ → Quaternion ℝ → Quaternion ℝ) :=
  Generic.sub_not_rightAutodistributive one_ne_zero

theorem left_alternative :
    ¬ Binary.LeftAlternative ((· - ·) : Quaternion ℝ → Quaternion ℝ → Quaternion ℝ) :=
  Generic.sub_not_leftAlternative (x := 1) fun h => absurd (congrArg QuaternionAlgebra.re h) (by norm_num)

theorem right_alternative :
    ¬ Binary.RightAlternative ((· - ·) : Quaternion ℝ → Quaternion ℝ → Quaternion ℝ) :=
  Generic.sub_not_rightAlternative (x := 1) fun h => absurd (congrArg QuaternionAlgebra.re h) (by norm_num)

theorem medial : Binary.Medial ((· - ·) : Quaternion ℝ → Quaternion ℝ → Quaternion ℝ) :=
  Generic.sub_medial

theorem jordan_identity :
    Binary.JordanIdentity ((· - ·) : Quaternion ℝ → Quaternion ℝ → Quaternion ℝ) :=
  Generic.sub_jordanIdentity

theorem left_divisible :
    Binary.LeftDivisible ((· - ·) : Quaternion ℝ → Quaternion ℝ → Quaternion ℝ) :=
  Generic.sub_leftDivisible

theorem right_divisible :
    Binary.RightDivisible ((· - ·) : Quaternion ℝ → Quaternion ℝ → Quaternion ℝ) :=
  Generic.sub_rightDivisible

theorem left_zero : ¬ Binary.LeftZero ((· - ·) : Quaternion ℝ → Quaternion ℝ → Quaternion ℝ) :=
  fun h => absurd (h 0 1) (by norm_num)

theorem right_zero : ¬ Binary.RightZero ((· - ·) : Quaternion ℝ → Quaternion ℝ → Quaternion ℝ) :=
  fun h => absurd (h 1 0) (by norm_num)

theorem conservative :
    ¬ Binary.Conservative ((· - ·) : Quaternion ℝ → Quaternion ℝ → Quaternion ℝ) :=
  fun h => absurd (h 1 1) (by norm_num)

theorem uniquely_regular :
    Binary.UniquelyRegular ((· - ·) : Quaternion ℝ → Quaternion ℝ → Quaternion ℝ) :=
  Generic.sub_uniquelyRegular

theorem power_associative :
    ¬ Binary.PowerAssociative ((· - ·) : Quaternion ℝ → Quaternion ℝ → Quaternion ℝ) :=
  Generic.sub_not_powerAssociative (x := 1) fun h => absurd (congrArg QuaternionAlgebra.re h) (by norm_num)

theorem moufang : ¬ Binary.Moufang ((· - ·) : Quaternion ℝ → Quaternion ℝ → Quaternion ℝ) :=
  Generic.sub_not_moufang (x := 1) fun h => absurd (congrArg QuaternionAlgebra.re h) (by norm_num)

theorem central : ¬ Binary.Central ((· - ·) : Quaternion ℝ → Quaternion ℝ → Quaternion ℝ) :=
  fun h => absurd (h 0 0 1) (by norm_num)

theorem left_involutory :
    Binary.LeftInvolutory ((· - ·) : Quaternion ℝ → Quaternion ℝ → Quaternion ℝ) :=
  fun a b => sub_sub_cancel a b

theorem rigid : ¬ Binary.Rigid ((· - ·) : Quaternion ℝ → Quaternion ℝ → Quaternion ℝ) :=
  Symmetries.not_rigid (-·) neg_neg (fun a b => by show -(a - b) = -a - -b; rw [neg_sub_neg, neg_sub]) (a := (1 : Quaternion ℝ)) fun h => by have h := congrArg (·.re) h; norm_num at h

end binary.quaternion.sub
