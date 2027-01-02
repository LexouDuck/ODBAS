import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Odbas.Artin
import Odbas.ExceptZero
import Odbas.Generic
import Odbas.Octonions
import Odbas.Radicable
import Odbas.RealSymmetries
import Odbas.Symmetries
import Odbas.Torsion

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

theorem left_inversible_except :
    Binary.Except.LeftInversible ((· * ·) : Odbas.Octonion → Odbas.Octonion → Odbas.Octonion) 0 :=
  ExceptZero.mul_leftInversible (fun _ => Hypercomplex.inv_mul)

theorem right_inversible :
    ¬ Binary.RightInversible ((· * ·) : Odbas.Octonion → Odbas.Octonion → Odbas.Octonion) :=
  Generic.mul_not_rightInversible

theorem right_inversible_except :
    Binary.Except.RightInversible ((· * ·) : Odbas.Octonion → Odbas.Octonion → Odbas.Octonion) 0 :=
  ExceptZero.mul_rightInversible (fun _ => Hypercomplex.mul_inv)

theorem regular : Binary.Regular ((· * ·) : Odbas.Octonion → Odbas.Octonion → Odbas.Octonion) :=
  Hypercomplex.regular

theorem uniquely_regular :
    Binary.UniquelyRegular ((· * ·) : Odbas.Octonion → Odbas.Octonion → Odbas.Octonion) :=
  Octonion.uniquelyRegular

theorem left_cancellative :
    ¬ Binary.LeftCancellative ((· * ·) : Odbas.Octonion → Odbas.Octonion → Odbas.Octonion) :=
  Generic.mul_not_leftCancellative

theorem left_cancellative_except :
    Binary.Except.LeftCancellative ((· * ·) : Odbas.Octonion → Odbas.Octonion → Odbas.Octonion) 0 :=
  ExceptZero.mul_leftCancellative ExceptZero.ofOctonion

theorem right_cancellative :
    ¬ Binary.RightCancellative ((· * ·) : Odbas.Octonion → Odbas.Octonion → Odbas.Octonion) :=
  Generic.mul_not_rightCancellative

theorem right_cancellative_except :
    Binary.Except.RightCancellative ((· * ·) : Odbas.Octonion → Odbas.Octonion → Odbas.Octonion) 0 :=
  ExceptZero.mul_rightCancellative ExceptZero.ofOctonion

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

theorem left_divisible_except :
    Binary.Except.LeftDivisible ((· * ·) : Odbas.Octonion → Odbas.Octonion → Odbas.Octonion) 0 :=
  ExceptZero.mul_leftDivisible ExceptZero.ofOctonion

theorem right_divisible_except :
    Binary.Except.RightDivisible ((· * ·) : Odbas.Octonion → Odbas.Octonion → Odbas.Octonion) 0 :=
  ExceptZero.mul_rightDivisible ExceptZero.ofOctonion

theorem inversible_except :
    Binary.Except.Inversible ((· * ·) : Odbas.Octonion → Odbas.Octonion → Odbas.Octonion) 0 :=
  ExceptZero.mul_inversible (fun _ => Hypercomplex.mul_inv) (fun _ => Hypercomplex.inv_mul)

theorem weakly_inversible_except :
    Binary.Except.WeaklyInversible ((· * ·) : Odbas.Octonion → Odbas.Octonion → Odbas.Octonion) 0 :=
  ExceptZero.mul_weaklyInversible (fun _ => Hypercomplex.mul_inv) (fun _ => Hypercomplex.inv_mul)

theorem torsion_free :
    ¬ Binary.TorsionFree ((· * ·) : Odbas.Octonion → Odbas.Octonion → Odbas.Octonion) :=
  Torsion.minus (R := Odbas.Octonion) (Torsion.minus_ne fun h => by
    have h : (2 : ℝ) • (1 : Odbas.Octonion) = 0 := by rw [two_smul]; exact h
    exact (smul_ne_zero two_ne_zero one_ne_zero) h)

theorem diassociative :
    Binary.Diassociative ((· * ·) : Odbas.Octonion → Odbas.Octonion → Odbas.Octonion) :=
  Hypercomplex.artin Octonion.leftAlternative Octonion.rightAlternative Octonion.moufang

theorem radicable : Binary.Radicable ((· * ·) : Odbas.Octonion → Odbas.Octonion → Odbas.Octonion) :=
  Radicable.hypercomplex (i := (⟨⟨0, 1, 0, 0⟩, 0⟩ : Octonion)) (by ext <;> simp)

theorem rigid : ¬ Binary.Rigid ((· * ·) : Odbas.Octonion → Odbas.Octonion → Odbas.Octonion) :=
  Symmetries.pairs_mul

end binary.octonion.mul
