import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Odbas.ExceptZero
import Odbas.Generic
import Odbas.Octonions
import Odbas.Radicable
import Odbas.RealSymmetries
import Odbas.Symmetries
import Odbas.Torsion

/-! (𝕊, ×) -/

namespace binary.sedenion.mul
open Odbas

theorem closed : Binary.Closed ((· * ·) : Odbas.Sedenion → Odbas.Sedenion → Odbas.Sedenion) :=
  Generic.mul_closed

theorem unital : Binary.Unital ((· * ·) : Odbas.Sedenion → Odbas.Sedenion → Odbas.Sedenion) :=
  Generic.mul_unital

theorem left_inversible :
    ¬ Binary.LeftInversible ((· * ·) : Odbas.Sedenion → Odbas.Sedenion → Odbas.Sedenion) :=
  Generic.mul_not_leftInversible

theorem left_inversible_except :
    Binary.Except.LeftInversible ((· * ·) : Odbas.Sedenion → Odbas.Sedenion → Odbas.Sedenion) 0 :=
  ExceptZero.mul_leftInversible (fun _ => Hypercomplex.inv_mul)

theorem right_inversible :
    ¬ Binary.RightInversible ((· * ·) : Odbas.Sedenion → Odbas.Sedenion → Odbas.Sedenion) :=
  Generic.mul_not_rightInversible

theorem right_inversible_except :
    Binary.Except.RightInversible ((· * ·) : Odbas.Sedenion → Odbas.Sedenion → Odbas.Sedenion) 0 :=
  ExceptZero.mul_rightInversible (fun _ => Hypercomplex.mul_inv)

theorem regular : Binary.Regular ((· * ·) : Odbas.Sedenion → Odbas.Sedenion → Odbas.Sedenion) :=
  Hypercomplex.regular

theorem uniquely_regular :
    ¬ Binary.UniquelyRegular ((· * ·) : Odbas.Sedenion → Odbas.Sedenion → Odbas.Sedenion) :=
  Sedenion.not_uniquelyRegular

theorem uniquely_regular_not_unique :
    Binary.NotUnique.UniquelyRegular ((· * ·) : Odbas.Sedenion → Odbas.Sedenion → Odbas.Sedenion) :=
  fun a => by
  rcases eq_or_ne a 0 with rfl | h
  · exact ⟨0, by simp⟩
  · exact ⟨a⁻¹, by simp only [Hypercomplex.mul_inv h, one_mul], by simp only [Hypercomplex.inv_mul h, one_mul]⟩

theorem left_cancellative :
    ¬ Binary.LeftCancellative ((· * ·) : Odbas.Sedenion → Odbas.Sedenion → Odbas.Sedenion) :=
  Generic.mul_not_leftCancellative

theorem right_cancellative :
    ¬ Binary.RightCancellative ((· * ·) : Odbas.Sedenion → Odbas.Sedenion → Odbas.Sedenion) :=
  Generic.mul_not_rightCancellative

theorem associative :
    ¬ Binary.Associative ((· * ·) : Odbas.Sedenion → Odbas.Sedenion → Odbas.Sedenion) :=
  Sedenion.not_associative

theorem flexible : Binary.Flexible ((· * ·) : Odbas.Sedenion → Odbas.Sedenion → Odbas.Sedenion) :=
  Sedenion.flexible

theorem commutative :
    ¬ Binary.Commutative ((· * ·) : Odbas.Sedenion → Odbas.Sedenion → Odbas.Sedenion) :=
  Sedenion.not_commutative

theorem absorbant :
    Binary.Absorbant ((· * ·) : Odbas.Sedenion → Odbas.Sedenion → Odbas.Sedenion) :=
  Generic.mul_absorbant

theorem idempotent :
    ¬ Binary.Idempotent ((· * ·) : Odbas.Sedenion → Odbas.Sedenion → Odbas.Sedenion) :=
  Generic.mul_not_idempotent Hypercomplex.square_ne

theorem conservative :
    ¬ Binary.Conservative ((· * ·) : Odbas.Sedenion → Odbas.Sedenion → Odbas.Sedenion) :=
  fun h => (h (Hypercomplex.real 2) (Hypercomplex.real 2)).elim Hypercomplex.square_ne Hypercomplex.square_ne

theorem unipotent :
    ¬ Binary.Unipotent ((· * ·) : Odbas.Sedenion → Odbas.Sedenion → Odbas.Sedenion) :=
  Generic.mul_not_unipotent

theorem left_zeropotent :
    ¬ Binary.LeftZeropotent ((· * ·) : Odbas.Sedenion → Odbas.Sedenion → Odbas.Sedenion) :=
  Generic.mul_not_leftZeropotent

theorem right_zeropotent :
    ¬ Binary.RightZeropotent ((· * ·) : Odbas.Sedenion → Odbas.Sedenion → Odbas.Sedenion) :=
  Generic.mul_not_rightZeropotent

theorem well_defined :
    Binary.WellDefined ((· * ·) : Odbas.Sedenion → Odbas.Sedenion → Odbas.Sedenion) :=
  Generic.mul_wellDefined

theorem left_unar :
    ¬ Binary.LeftUnar ((· * ·) : Odbas.Sedenion → Odbas.Sedenion → Odbas.Sedenion) :=
  Generic.mul_not_leftUnar

theorem right_unar :
    ¬ Binary.RightUnar ((· * ·) : Odbas.Sedenion → Odbas.Sedenion → Odbas.Sedenion) :=
  Generic.mul_not_rightUnar

theorem left_zero :
    ¬ Binary.LeftZero ((· * ·) : Odbas.Sedenion → Odbas.Sedenion → Odbas.Sedenion) :=
  fun h => one_ne_zero ((h 1 0).symm.trans (mul_zero 1))

theorem right_zero :
    ¬ Binary.RightZero ((· * ·) : Odbas.Sedenion → Odbas.Sedenion → Odbas.Sedenion) :=
  fun h => one_ne_zero ((h 0 1).symm.trans (zero_mul 1))

theorem left_autodistributive :
    ¬ Binary.LeftAutodistributive ((· * ·) : Odbas.Sedenion → Odbas.Sedenion → Odbas.Sedenion) :=
  Generic.mul_not_leftAutodistributive Hypercomplex.square_ne

theorem right_autodistributive :
    ¬ Binary.RightAutodistributive ((· * ·) : Odbas.Sedenion → Odbas.Sedenion → Odbas.Sedenion) :=
  Generic.mul_not_rightAutodistributive Hypercomplex.square_ne

theorem power_associative :
    Binary.PowerAssociative ((· * ·) : Odbas.Sedenion → Odbas.Sedenion → Odbas.Sedenion) :=
  Hypercomplex.powerAssociative

theorem moufang : ¬ Binary.Moufang ((· * ·) : Odbas.Sedenion → Odbas.Sedenion → Odbas.Sedenion) :=
  Sedenion.not_moufang

theorem left_alternative :
    ¬ Binary.LeftAlternative ((· * ·) : Odbas.Sedenion → Odbas.Sedenion → Odbas.Sedenion) :=
  Sedenion.not_leftAlternative

theorem right_alternative :
    ¬ Binary.RightAlternative ((· * ·) : Odbas.Sedenion → Odbas.Sedenion → Odbas.Sedenion) :=
  Sedenion.not_rightAlternative

theorem left_semimedial :
    ¬ Binary.LeftSemimedial ((· * ·) : Odbas.Sedenion → Odbas.Sedenion → Odbas.Sedenion) :=
  Sedenion.not_leftSemimedial

theorem right_semimedial :
    ¬ Binary.RightSemimedial ((· * ·) : Odbas.Sedenion → Odbas.Sedenion → Odbas.Sedenion) :=
  Sedenion.not_rightSemimedial

theorem medial : ¬ Binary.Medial ((· * ·) : Odbas.Sedenion → Odbas.Sedenion → Odbas.Sedenion) :=
  fun h => Sedenion.not_leftSemimedial fun a b c => h a a b c

theorem jordan_identity :
    Binary.JordanIdentity ((· * ·) : Odbas.Sedenion → Odbas.Sedenion → Odbas.Sedenion) :=
  Hypercomplex.jordanIdentity Sedenion.flexible

theorem central : ¬ Binary.Central ((· * ·) : Odbas.Sedenion → Odbas.Sedenion → Odbas.Sedenion) :=
  fun h => one_ne_zero ((h 0 1 1).symm.trans (by simp))

theorem periodic :
    ¬ Binary.Periodic ((· * ·) : Odbas.Sedenion → Odbas.Sedenion → Odbas.Sedenion) :=
  Generic.mul_not_periodic

theorem centerless :
    ¬ Binary.Centerless ((· * ·) : Odbas.Sedenion → Odbas.Sedenion → Odbas.Sedenion) :=
  Generic.mul_not_centerless

theorem inversible_except :
    Binary.Except.Inversible ((· * ·) : Odbas.Sedenion → Odbas.Sedenion → Odbas.Sedenion) 0 :=
  ExceptZero.mul_inversible (fun _ => Hypercomplex.mul_inv) (fun _ => Hypercomplex.inv_mul)

theorem weakly_inversible_except :
    Binary.Except.WeaklyInversible ((· * ·) : Odbas.Sedenion → Odbas.Sedenion → Odbas.Sedenion) 0 :=
  ExceptZero.mul_weaklyInversible (fun _ => Hypercomplex.mul_inv) (fun _ => Hypercomplex.inv_mul)

theorem torsion_free :
    ¬ Binary.TorsionFree ((· * ·) : Odbas.Sedenion → Odbas.Sedenion → Odbas.Sedenion) :=
  Torsion.minus (R := Odbas.Sedenion) (Torsion.minus_ne fun h => by
    have h : (2 : ℝ) • (1 : Odbas.Sedenion) = 0 := by rw [two_smul]; exact h
    exact (smul_ne_zero two_ne_zero one_ne_zero) h)

theorem radicable : Binary.Radicable ((· * ·) : Odbas.Sedenion → Odbas.Sedenion → Odbas.Sedenion) :=
  Radicable.hypercomplex (i := (⟨⟨⟨0, 1, 0, 0⟩, 0⟩, 0⟩ : Sedenion)) (by ext <;> simp)

theorem rigid : ¬ Binary.Rigid ((· * ·) : Odbas.Sedenion → Odbas.Sedenion → Odbas.Sedenion) :=
  Symmetries.pairs_mul

end binary.sedenion.mul
