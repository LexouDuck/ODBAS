import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Basic.NNReal.Defs
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Odbas.Averages
import Odbas.NearMisses
import Odbas.Symmetries

/-! (ℝ⁺, mean_H) -/

namespace binary.real_nonneg.mean_harmonic
open Odbas

private theorem harmonic : Averages.Harmonic (fun a b => 2 * a * b / (a + b) : NNReal → NNReal → NNReal)
    ((↑) : NNReal → ℝ) 0 (1 / 2) 1 where
  injective h := NNReal.coe_injective h
  same _ _ := by push_cast; rfl
  positive := NNReal.coe_nonneg
  zero := rfl
  half := by push_cast; rfl
  one := rfl

theorem well_defined :
    Binary.WellDefined (fun a b => 2 * a * b / (a + b) : NNReal → NNReal → NNReal) :=
  Averages.wellDefined

theorem closed : Binary.Closed (fun a b => 2 * a * b / (a + b) : NNReal → NNReal → NNReal) :=
  Averages.closed

theorem unital : ¬ Binary.Unital (fun a b => 2 * a * b / (a + b) : NNReal → NNReal → NNReal) :=
  harmonic.zeroed.not_unital

theorem left_unital :
    ¬ Binary.LeftUnital (fun a b => 2 * a * b / (a + b) : NNReal → NNReal → NNReal) :=
  harmonic.zeroed.not_leftUnital

theorem right_unital :
    ¬ Binary.RightUnital (fun a b => 2 * a * b / (a + b) : NNReal → NNReal → NNReal) :=
  harmonic.zeroed.not_rightUnital

theorem inversible :
    ¬ Binary.Inversible (fun a b => 2 * a * b / (a + b) : NNReal → NNReal → NNReal) :=
  harmonic.zeroed.not_inversible

theorem left_inversible :
    ¬ Binary.LeftInversible (fun a b => 2 * a * b / (a + b) : NNReal → NNReal → NNReal) :=
  harmonic.zeroed.not_leftInversible

theorem right_inversible :
    ¬ Binary.RightInversible (fun a b => 2 * a * b / (a + b) : NNReal → NNReal → NNReal) :=
  harmonic.zeroed.not_rightInversible

theorem weakly_inversible :
    ¬ Binary.WeaklyInversible (fun a b => 2 * a * b / (a + b) : NNReal → NNReal → NNReal) :=
  harmonic.zeroed.not_weaklyInversible

theorem regular : Binary.Regular (fun a b => 2 * a * b / (a + b) : NNReal → NNReal → NNReal) :=
  Averages.regular harmonic.average

theorem uniquely_regular :
    Binary.UniquelyRegular (fun a b => 2 * a * b / (a + b) : NNReal → NNReal → NNReal) :=
  harmonic.zeroed.uniquelyRegular

theorem left_cancellative :
    ¬ Binary.LeftCancellative (fun a b => 2 * a * b / (a + b) : NNReal → NNReal → NNReal) :=
  harmonic.zeroed.not_leftCancellative

theorem left_cancellative_except :
    Binary.Except.LeftCancellative (fun a b => 2 * a * b / (a + b) : NNReal → NNReal → NNReal) 0 :=
  fun _ _ _ h _ _ => harmonic.cancel h

theorem right_cancellative :
    ¬ Binary.RightCancellative (fun a b => 2 * a * b / (a + b) : NNReal → NNReal → NNReal) :=
  harmonic.zeroed.not_rightCancellative

theorem right_cancellative_except :
    Binary.Except.RightCancellative (fun a b => 2 * a * b / (a + b) : NNReal → NNReal → NNReal) 0 :=
  fun a b c h _ _ k => harmonic.cancel h <|
  (harmonic.average.commutative a b).trans (k.trans (harmonic.average.commutative c a))

theorem associative :
    ¬ Binary.Associative (fun a b => 2 * a * b / (a + b) : NNReal → NNReal → NNReal) :=
  harmonic.zeroed.not_associative

theorem flexible : Binary.Flexible (fun a b => 2 * a * b / (a + b) : NNReal → NNReal → NNReal) :=
  Averages.flexible harmonic.average

theorem commutative :
    Binary.Commutative (fun a b => 2 * a * b / (a + b) : NNReal → NNReal → NNReal) :=
  Averages.commutative harmonic.average

theorem centerless :
    ¬ Binary.Centerless (fun a b => 2 * a * b / (a + b) : NNReal → NNReal → NNReal) :=
  harmonic.zeroed.not_centerless

theorem anticommutative :
    ¬ Binary.Anticommutative (fun a b => 2 * a * b / (a + b) : NNReal → NNReal → NNReal) :=
  harmonic.zeroed.not_anticommutative

theorem left_anticommutative :
    ¬ Binary.LeftAnticommutative (fun a b => 2 * a * b / (a + b) : NNReal → NNReal → NNReal) :=
  harmonic.zeroed.not_leftAnticommutative

theorem right_anticommutative :
    ¬ Binary.RightAnticommutative (fun a b => 2 * a * b / (a + b) : NNReal → NNReal → NNReal) :=
  harmonic.zeroed.not_rightAnticommutative

theorem absorbant : Binary.Absorbant (fun a b => 2 * a * b / (a + b) : NNReal → NNReal → NNReal) :=
  harmonic.zeroed.absorbant

theorem left_absorbant :
    Binary.LeftAbsorbant (fun a b => 2 * a * b / (a + b) : NNReal → NNReal → NNReal) :=
  harmonic.zeroed.leftAbsorbant

theorem right_absorbant :
    Binary.RightAbsorbant (fun a b => 2 * a * b / (a + b) : NNReal → NNReal → NNReal) :=
  harmonic.zeroed.rightAbsorbant

theorem idempotent :
    Binary.Idempotent (fun a b => 2 * a * b / (a + b) : NNReal → NNReal → NNReal) :=
  Averages.idempotent harmonic.average

theorem conservative :
    ¬ Binary.Conservative (fun a b => 2 * a * b / (a + b) : NNReal → NNReal → NNReal) :=
  harmonic.zeroed.not_conservative

theorem unipotent :
    ¬ Binary.Unipotent (fun a b => 2 * a * b / (a + b) : NNReal → NNReal → NNReal) :=
  harmonic.zeroed.not_unipotent

theorem periodic : ¬ Binary.Periodic (fun a b => 2 * a * b / (a + b) : NNReal → NNReal → NNReal) :=
  harmonic.zeroed.not_periodic

theorem left_zeropotent :
    ¬ Binary.LeftZeropotent (fun a b => 2 * a * b / (a + b) : NNReal → NNReal → NNReal) :=
  harmonic.zeroed.not_leftZeropotent

theorem right_zeropotent :
    ¬ Binary.RightZeropotent (fun a b => 2 * a * b / (a + b) : NNReal → NNReal → NNReal) :=
  harmonic.zeroed.not_rightZeropotent

theorem left_unar :
    ¬ Binary.LeftUnar (fun a b => 2 * a * b / (a + b) : NNReal → NNReal → NNReal) :=
  harmonic.zeroed.not_leftUnar

theorem right_unar :
    ¬ Binary.RightUnar (fun a b => 2 * a * b / (a + b) : NNReal → NNReal → NNReal) :=
  harmonic.zeroed.not_rightUnar

theorem left_zero :
    ¬ Binary.LeftZero (fun a b => 2 * a * b / (a + b) : NNReal → NNReal → NNReal) :=
  harmonic.zeroed.not_leftZero

theorem right_zero :
    ¬ Binary.RightZero (fun a b => 2 * a * b / (a + b) : NNReal → NNReal → NNReal) :=
  harmonic.zeroed.not_rightZero

theorem left_autodistributive :
    Binary.LeftAutodistributive (fun a b => 2 * a * b / (a + b) : NNReal → NNReal → NNReal) :=
  Averages.leftAutodistributive harmonic.average

theorem right_autodistributive :
    Binary.RightAutodistributive (fun a b => 2 * a * b / (a + b) : NNReal → NNReal → NNReal) :=
  Averages.rightAutodistributive harmonic.average

theorem moufang : ¬ Binary.Moufang (fun a b => 2 * a * b / (a + b) : NNReal → NNReal → NNReal) :=
  harmonic.zeroed.not_moufang

theorem left_alternative :
    ¬ Binary.LeftAlternative (fun a b => 2 * a * b / (a + b) : NNReal → NNReal → NNReal) :=
  harmonic.zeroed.not_leftAlternative

theorem right_alternative :
    ¬ Binary.RightAlternative (fun a b => 2 * a * b / (a + b) : NNReal → NNReal → NNReal) :=
  harmonic.zeroed.not_rightAlternative

theorem left_semimedial :
    Binary.LeftSemimedial (fun a b => 2 * a * b / (a + b) : NNReal → NNReal → NNReal) :=
  Averages.leftSemimedial harmonic.average

theorem right_semimedial :
    Binary.RightSemimedial (fun a b => 2 * a * b / (a + b) : NNReal → NNReal → NNReal) :=
  Averages.rightSemimedial harmonic.average

theorem medial : Binary.Medial (fun a b => 2 * a * b / (a + b) : NNReal → NNReal → NNReal) :=
  Averages.medial harmonic.average

theorem jordan_identity :
    Binary.JordanIdentity (fun a b => 2 * a * b / (a + b) : NNReal → NNReal → NNReal) :=
  Averages.jordanIdentity harmonic.average

theorem central : ¬ Binary.Central (fun a b => 2 * a * b / (a + b) : NNReal → NNReal → NNReal) :=
  harmonic.zeroed.not_central

theorem left_divisible :
    ¬ Binary.LeftDivisible (fun a b => 2 * a * b / (a + b) : NNReal → NNReal → NNReal) :=
  harmonic.zeroed.not_leftDivisible

theorem right_divisible :
    ¬ Binary.RightDivisible (fun a b => 2 * a * b / (a + b) : NNReal → NNReal → NNReal) :=
  harmonic.zeroed.not_rightDivisible

theorem left_regular :
    ¬ Binary.LeftRegular (fun a b => 2 * a * b / (a + b) : NNReal → NNReal → NNReal) :=
  fun h => by
  have h := h 1 2
  norm_num at h

theorem rigid : ¬ Binary.Rigid (fun a b => 2 * a * b / (a + b) : NNReal → NNReal → NNReal) :=
  Symmetries.not_rigid_pair (2 * ·) (· / 2) (fun a => mul_div_cancel_left₀ a two_ne_zero) (fun a => mul_div_cancel₀ a two_ne_zero)
  (fun a b => by field_simp) (a := 1) (by norm_num)

end binary.real_nonneg.mean_harmonic
