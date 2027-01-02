import Mathlib.Algebra.Group.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Odbas.Octonions
import Odbas.Symmetries

/-! (𝕆, −) -/

namespace binary.octonion.sub
open Odbas

theorem closed : Binary.Closed ((· - ·) : Octonion → Octonion → Octonion) :=
  Generic.sub_closed

theorem left_unital : ¬ Binary.LeftUnital ((· - ·) : Octonion → Octonion → Octonion) :=
  Generic.sub_not_leftUnital (x := 1) Hypercomplex.two_ne

theorem right_unital : Binary.RightUnital ((· - ·) : Octonion → Octonion → Octonion) :=
  Generic.sub_rightUnital

theorem weakly_inversible : Binary.WeaklyInversible ((· - ·) : Octonion → Octonion → Octonion) :=
  Generic.sub_weaklyInversible

theorem associative : ¬ Binary.Associative ((· - ·) : Octonion → Octonion → Octonion) :=
  Generic.sub_not_associative (x := 1) Hypercomplex.two_ne

theorem flexible : ¬ Binary.Flexible ((· - ·) : Octonion → Octonion → Octonion) :=
  Generic.sub_not_flexible (x := 1) Hypercomplex.two_ne

theorem commutative : ¬ Binary.Commutative ((· - ·) : Octonion → Octonion → Octonion) :=
  Generic.sub_not_commutative (x := 1) Hypercomplex.two_ne

theorem left_absorbant :
    ¬ Binary.LeftAbsorbant ((· - ·) : Octonion → Octonion → Octonion) :=
  Generic.sub_not_leftAbsorbant (x := 1) one_ne_zero

theorem right_absorbant :
    ¬ Binary.RightAbsorbant ((· - ·) : Octonion → Octonion → Octonion) :=
  Generic.sub_not_rightAbsorbant (x := 1) one_ne_zero

theorem idempotent : ¬ Binary.Idempotent ((· - ·) : Octonion → Octonion → Octonion) :=
  Generic.sub_not_idempotent (x := 1) one_ne_zero

theorem unipotent : Binary.Unipotent ((· - ·) : Octonion → Octonion → Octonion) :=
  Generic.sub_unipotent

theorem left_zeropotent :
    ¬ Binary.LeftZeropotent ((· - ·) : Octonion → Octonion → Octonion) :=
  Generic.sub_not_leftZeropotent (x := 1) one_ne_zero

theorem right_zeropotent :
    ¬ Binary.RightZeropotent ((· - ·) : Octonion → Octonion → Octonion) :=
  Generic.sub_not_rightZeropotent (x := 1) one_ne_zero

theorem well_defined : Binary.WellDefined ((· - ·) : Octonion → Octonion → Octonion) :=
  Generic.sub_wellDefined

theorem left_unar : ¬ Binary.LeftUnar ((· - ·) : Octonion → Octonion → Octonion) :=
  Generic.sub_not_leftUnar (x := 1) one_ne_zero

theorem right_unar : ¬ Binary.RightUnar ((· - ·) : Octonion → Octonion → Octonion) :=
  Generic.sub_not_rightUnar (x := 1) one_ne_zero

theorem left_autodistributive :
    ¬ Binary.LeftAutodistributive ((· - ·) : Octonion → Octonion → Octonion) :=
  Generic.sub_not_leftAutodistributive (x := 1) one_ne_zero

theorem right_autodistributive :
    ¬ Binary.RightAutodistributive ((· - ·) : Octonion → Octonion → Octonion) :=
  Generic.sub_not_rightAutodistributive (x := 1) one_ne_zero

theorem left_alternative :
    ¬ Binary.LeftAlternative ((· - ·) : Octonion → Octonion → Octonion) :=
  Generic.sub_not_leftAlternative (x := 1) Hypercomplex.two_ne

theorem right_alternative :
    ¬ Binary.RightAlternative ((· - ·) : Octonion → Octonion → Octonion) :=
  Generic.sub_not_rightAlternative (x := 1) Hypercomplex.two_ne

theorem medial : Binary.Medial ((· - ·) : Octonion → Octonion → Octonion) :=
  Generic.sub_medial

theorem jordan_identity :
    Binary.JordanIdentity ((· - ·) : Octonion → Octonion → Octonion) :=
  Generic.sub_jordanIdentity

theorem left_divisible :
    Binary.LeftDivisible ((· - ·) : Octonion → Octonion → Octonion) :=
  Generic.sub_leftDivisible

theorem right_divisible :
    Binary.RightDivisible ((· - ·) : Octonion → Octonion → Octonion) :=
  Generic.sub_rightDivisible

theorem left_zero : ¬ Binary.LeftZero ((· - ·) : Octonion → Octonion → Octonion) :=
  fun h => absurd (h 0 1) (by norm_num)

theorem right_zero : ¬ Binary.RightZero ((· - ·) : Octonion → Octonion → Octonion) :=
  fun h => absurd (h 1 0) (by norm_num)

theorem conservative : ¬ Binary.Conservative ((· - ·) : Octonion → Octonion → Octonion) :=
  fun h => absurd (h 1 1) (by norm_num)

theorem uniquely_regular :
    Binary.UniquelyRegular ((· - ·) : Octonion → Octonion → Octonion) :=
  Generic.sub_uniquelyRegular

theorem power_associative :
    ¬ Binary.PowerAssociative ((· - ·) : Octonion → Octonion → Octonion) :=
  Generic.sub_not_powerAssociative (x := 1) Hypercomplex.two_ne

theorem moufang : ¬ Binary.Moufang ((· - ·) : Octonion → Octonion → Octonion) :=
  Generic.sub_not_moufang (x := 1) Hypercomplex.two_ne

theorem central : ¬ Binary.Central ((· - ·) : Octonion → Octonion → Octonion) :=
  fun h => absurd (h 0 0 1) (by norm_num)

theorem left_involutory :
    Binary.LeftInvolutory ((· - ·) : Odbas.Octonion → Odbas.Octonion → Odbas.Octonion) :=
  fun a b => sub_sub_cancel a b

theorem rigid : ¬ Binary.Rigid ((· - ·) : Odbas.Octonion → Odbas.Octonion → Odbas.Octonion) :=
  Symmetries.not_rigid (-·) neg_neg (fun a b => by show -(a - b) = -a - -b; rw [neg_sub_neg, neg_sub]) (a := (1 : Octonion)) fun h => by
    have k : (1 + 1) • (1 : Octonion) = 0 := by rw [succ_nsmul, one_nsmul]; exact eq_neg_iff_add_eq_zero.mp h.symm
    exact Hypercomplex.nsmul_ne 1 k

end binary.octonion.sub
