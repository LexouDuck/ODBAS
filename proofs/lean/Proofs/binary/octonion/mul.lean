import Odbas.Generic
import Odbas.Octonions

/-! (𝕆, ×) -/

namespace binary.octonion.mul
open Odbas

theorem closed : Binary.Closed ((· * ·) : Odbas.Octonion → Odbas.Octonion → Odbas.Octonion) :=
  Generic.mul_closed

theorem unital : Binary.Unital ((· * ·) : Odbas.Octonion → Odbas.Octonion → Odbas.Octonion) :=
  Generic.mul_unital

theorem left_inversible :
    ¬ Binary.LeftInversible ((· * ·) : Odbas.Octonion → Odbas.Octonion → Odbas.Octonion) :=
  Generic.mul_not_leftInversible

theorem right_inversible :
    ¬ Binary.RightInversible ((· * ·) : Odbas.Octonion → Odbas.Octonion → Odbas.Octonion) :=
  Generic.mul_not_rightInversible

theorem regular : Binary.Regular ((· * ·) : Odbas.Octonion → Odbas.Octonion → Odbas.Octonion) :=
  Hypercomplex.regular

theorem uniquely_regular :
    Binary.UniquelyRegular ((· * ·) : Odbas.Octonion → Odbas.Octonion → Odbas.Octonion) :=
  Octonion.uniquelyRegular

theorem left_cancellative :
    ¬ Binary.LeftCancellative ((· * ·) : Odbas.Octonion → Odbas.Octonion → Odbas.Octonion) :=
  Generic.mul_not_leftCancellative

theorem right_cancellative :
    ¬ Binary.RightCancellative ((· * ·) : Odbas.Octonion → Odbas.Octonion → Odbas.Octonion) :=
  Generic.mul_not_rightCancellative

theorem associative :
    ¬ Binary.Associative ((· * ·) : Odbas.Octonion → Odbas.Octonion → Odbas.Octonion) :=
  Octonion.not_associative

theorem flexible : Binary.Flexible ((· * ·) : Odbas.Octonion → Odbas.Octonion → Odbas.Octonion) :=
  Octonion.flexible

theorem commutative :
    ¬ Binary.Commutative ((· * ·) : Odbas.Octonion → Odbas.Octonion → Odbas.Octonion) :=
  Octonion.not_commutative

theorem absorbant :
    Binary.Absorbant ((· * ·) : Odbas.Octonion → Odbas.Octonion → Odbas.Octonion) :=
  Generic.mul_absorbant

theorem idempotent :
    ¬ Binary.Idempotent ((· * ·) : Odbas.Octonion → Odbas.Octonion → Odbas.Octonion) :=
  Generic.mul_not_idempotent Hypercomplex.square_ne

theorem conservative :
    ¬ Binary.Conservative ((· * ·) : Odbas.Octonion → Odbas.Octonion → Odbas.Octonion) :=
  fun h => (h (Hypercomplex.real 2) (Hypercomplex.real 2)).elim Hypercomplex.square_ne Hypercomplex.square_ne

theorem unipotent :
    ¬ Binary.Unipotent ((· * ·) : Odbas.Octonion → Odbas.Octonion → Odbas.Octonion) :=
  Generic.mul_not_unipotent

theorem left_zeropotent :
    ¬ Binary.LeftZeropotent ((· * ·) : Odbas.Octonion → Odbas.Octonion → Odbas.Octonion) :=
  Generic.mul_not_leftZeropotent

theorem right_zeropotent :
    ¬ Binary.RightZeropotent ((· * ·) : Odbas.Octonion → Odbas.Octonion → Odbas.Octonion) :=
  Generic.mul_not_rightZeropotent

theorem well_defined :
    Binary.WellDefined ((· * ·) : Odbas.Octonion → Odbas.Octonion → Odbas.Octonion) :=
  Generic.mul_wellDefined

theorem left_unar :
    ¬ Binary.LeftUnar ((· * ·) : Odbas.Octonion → Odbas.Octonion → Odbas.Octonion) :=
  Generic.mul_not_leftUnar

theorem right_unar :
    ¬ Binary.RightUnar ((· * ·) : Odbas.Octonion → Odbas.Octonion → Odbas.Octonion) :=
  Generic.mul_not_rightUnar

theorem left_zero :
    ¬ Binary.LeftZero ((· * ·) : Odbas.Octonion → Odbas.Octonion → Odbas.Octonion) :=
  fun h => one_ne_zero ((h 1 0).symm.trans (mul_zero 1))

theorem right_zero :
    ¬ Binary.RightZero ((· * ·) : Odbas.Octonion → Odbas.Octonion → Odbas.Octonion) :=
  fun h => one_ne_zero ((h 0 1).symm.trans (zero_mul 1))

theorem left_autodistributive :
    ¬ Binary.LeftAutodistributive ((· * ·) : Odbas.Octonion → Odbas.Octonion → Odbas.Octonion) :=
  Generic.mul_not_leftAutodistributive Hypercomplex.square_ne

theorem right_autodistributive :
    ¬ Binary.RightAutodistributive ((· * ·) : Odbas.Octonion → Odbas.Octonion → Odbas.Octonion) :=
  Generic.mul_not_rightAutodistributive Hypercomplex.square_ne

theorem power_associative :
    Binary.PowerAssociative ((· * ·) : Odbas.Octonion → Odbas.Octonion → Odbas.Octonion) :=
  Hypercomplex.powerAssociative

theorem moufang : Binary.Moufang ((· * ·) : Odbas.Octonion → Odbas.Octonion → Odbas.Octonion) :=
  Octonion.moufang

theorem left_alternative :
    Binary.LeftAlternative ((· * ·) : Odbas.Octonion → Odbas.Octonion → Odbas.Octonion) :=
  Octonion.leftAlternative

theorem right_alternative :
    Binary.RightAlternative ((· * ·) : Odbas.Octonion → Odbas.Octonion → Odbas.Octonion) :=
  Octonion.rightAlternative

theorem left_semimedial :
    ¬ Binary.LeftSemimedial ((· * ·) : Odbas.Octonion → Odbas.Octonion → Odbas.Octonion) :=
  Octonion.not_leftSemimedial

theorem right_semimedial :
    ¬ Binary.RightSemimedial ((· * ·) : Odbas.Octonion → Odbas.Octonion → Odbas.Octonion) :=
  Octonion.not_rightSemimedial

theorem medial : ¬ Binary.Medial ((· * ·) : Odbas.Octonion → Odbas.Octonion → Odbas.Octonion) :=
  fun h => Octonion.not_leftSemimedial fun a b c => h a a b c

theorem jordan_identity :
    Binary.JordanIdentity ((· * ·) : Odbas.Octonion → Odbas.Octonion → Odbas.Octonion) :=
  Hypercomplex.jordanIdentity Octonion.flexible

theorem central : ¬ Binary.Central ((· * ·) : Odbas.Octonion → Odbas.Octonion → Odbas.Octonion) :=
  fun h => one_ne_zero ((h 0 1 1).symm.trans (by simp))

theorem periodic :
    ¬ Binary.Periodic ((· * ·) : Odbas.Octonion → Odbas.Octonion → Odbas.Octonion) :=
  Generic.mul_not_periodic

theorem centerless :
    ¬ Binary.Centerless ((· * ·) : Odbas.Octonion → Odbas.Octonion → Odbas.Octonion) :=
  Generic.mul_not_centerless

end binary.octonion.mul
