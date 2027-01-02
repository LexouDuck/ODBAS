import Mathlib.Algebra.Group.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Odbas.Octonions
import Odbas.Symmetries

/-! (𝕊, −) -/

namespace binary.sedenion.sub
open Odbas

theorem closed : Binary.Closed ((· - ·) : Sedenion → Sedenion → Sedenion) :=
  Generic.sub_closed

theorem left_unital :
    ¬ Binary.LeftUnital ((· - ·) : Sedenion → Sedenion → Sedenion) :=
  Generic.sub_not_leftUnital (x := 1) Hypercomplex.two_ne

theorem right_unital :
    Binary.RightUnital ((· - ·) : Sedenion → Sedenion → Sedenion) :=
  Generic.sub_rightUnital

theorem weakly_inversible : Binary.WeaklyInversible ((· - ·) : Sedenion → Sedenion → Sedenion) :=
  Generic.sub_weaklyInversible

theorem associative :
    ¬ Binary.Associative ((· - ·) : Sedenion → Sedenion → Sedenion) :=
  Generic.sub_not_associative (x := 1) Hypercomplex.two_ne

theorem flexible : ¬ Binary.Flexible ((· - ·) : Sedenion → Sedenion → Sedenion) :=
  Generic.sub_not_flexible (x := 1) Hypercomplex.two_ne

theorem commutative :
    ¬ Binary.Commutative ((· - ·) : Sedenion → Sedenion → Sedenion) :=
  Generic.sub_not_commutative (x := 1) Hypercomplex.two_ne

theorem left_absorbant :
    ¬ Binary.LeftAbsorbant ((· - ·) : Sedenion → Sedenion → Sedenion) :=
  Generic.sub_not_leftAbsorbant (x := 1) one_ne_zero

theorem right_absorbant :
    ¬ Binary.RightAbsorbant ((· - ·) : Sedenion → Sedenion → Sedenion) :=
  Generic.sub_not_rightAbsorbant (x := 1) one_ne_zero

theorem idempotent : ¬ Binary.Idempotent ((· - ·) : Sedenion → Sedenion → Sedenion) :=
  Generic.sub_not_idempotent (x := 1) one_ne_zero

theorem unipotent : Binary.Unipotent ((· - ·) : Sedenion → Sedenion → Sedenion) :=
  Generic.sub_unipotent

theorem left_zeropotent :
    ¬ Binary.LeftZeropotent ((· - ·) : Sedenion → Sedenion → Sedenion) :=
  Generic.sub_not_leftZeropotent (x := 1) one_ne_zero

theorem right_zeropotent :
    ¬ Binary.RightZeropotent ((· - ·) : Sedenion → Sedenion → Sedenion) :=
  Generic.sub_not_rightZeropotent (x := 1) one_ne_zero

theorem well_defined :
    Binary.WellDefined ((· - ·) : Sedenion → Sedenion → Sedenion) :=
  Generic.sub_wellDefined

theorem left_unar : ¬ Binary.LeftUnar ((· - ·) : Sedenion → Sedenion → Sedenion) :=
  Generic.sub_not_leftUnar (x := 1) one_ne_zero

theorem right_unar : ¬ Binary.RightUnar ((· - ·) : Sedenion → Sedenion → Sedenion) :=
  Generic.sub_not_rightUnar (x := 1) one_ne_zero

theorem left_autodistributive :
    ¬ Binary.LeftAutodistributive ((· - ·) : Sedenion → Sedenion → Sedenion) :=
  Generic.sub_not_leftAutodistributive (x := 1) one_ne_zero

theorem right_autodistributive :
    ¬ Binary.RightAutodistributive ((· - ·) : Sedenion → Sedenion → Sedenion) :=
  Generic.sub_not_rightAutodistributive (x := 1) one_ne_zero

theorem left_alternative :
    ¬ Binary.LeftAlternative ((· - ·) : Sedenion → Sedenion → Sedenion) :=
  Generic.sub_not_leftAlternative (x := 1) Hypercomplex.two_ne

theorem right_alternative :
    ¬ Binary.RightAlternative ((· - ·) : Sedenion → Sedenion → Sedenion) :=
  Generic.sub_not_rightAlternative (x := 1) Hypercomplex.two_ne

theorem medial : Binary.Medial ((· - ·) : Sedenion → Sedenion → Sedenion) :=
  Generic.sub_medial

theorem jordan_identity :
    Binary.JordanIdentity ((· - ·) : Sedenion → Sedenion → Sedenion) :=
  Generic.sub_jordanIdentity

theorem left_divisible :
    Binary.LeftDivisible ((· - ·) : Sedenion → Sedenion → Sedenion) :=
  Generic.sub_leftDivisible

theorem right_divisible :
    Binary.RightDivisible ((· - ·) : Sedenion → Sedenion → Sedenion) :=
  Generic.sub_rightDivisible

theorem left_zero : ¬ Binary.LeftZero ((· - ·) : Sedenion → Sedenion → Sedenion) :=
  fun h => absurd (h 0 1) (by norm_num)

theorem right_zero : ¬ Binary.RightZero ((· - ·) : Sedenion → Sedenion → Sedenion) :=
  fun h => absurd (h 1 0) (by norm_num)

theorem conservative :
    ¬ Binary.Conservative ((· - ·) : Sedenion → Sedenion → Sedenion) :=
  fun h => absurd (h 1 1) (by norm_num)

theorem uniquely_regular :
    Binary.UniquelyRegular ((· - ·) : Sedenion → Sedenion → Sedenion) :=
  Generic.sub_uniquelyRegular

theorem power_associative :
    ¬ Binary.PowerAssociative ((· - ·) : Sedenion → Sedenion → Sedenion) :=
  Generic.sub_not_powerAssociative (x := 1) Hypercomplex.two_ne

theorem moufang : ¬ Binary.Moufang ((· - ·) : Sedenion → Sedenion → Sedenion) :=
  Generic.sub_not_moufang (x := 1) Hypercomplex.two_ne

theorem central : ¬ Binary.Central ((· - ·) : Sedenion → Sedenion → Sedenion) :=
  fun h => absurd (h 0 0 1) (by norm_num)

theorem left_involutory :
    Binary.LeftInvolutory ((· - ·) : Odbas.Sedenion → Odbas.Sedenion → Odbas.Sedenion) :=
  fun a b => sub_sub_cancel a b

theorem rigid : ¬ Binary.Rigid ((· - ·) : Odbas.Sedenion → Odbas.Sedenion → Odbas.Sedenion) :=
  Symmetries.not_rigid (-·) neg_neg (fun a b => by show -(a - b) = -a - -b; rw [neg_sub_neg, neg_sub]) (a := (1 : Sedenion)) fun h => by
    have k : (1 + 1) • (1 : Sedenion) = 0 := by rw [succ_nsmul, one_nsmul]; exact eq_neg_iff_add_eq_zero.mp h.symm
    exact Hypercomplex.nsmul_ne 1 k

end binary.sedenion.sub
