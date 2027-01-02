import Mathlib.Basic.NNReal.Defs
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Odbas.Averages
import Odbas.Symmetries

/-! (ℝ⁺, mean) -/

namespace binary.real_nonneg.mean
open Odbas

private theorem halfway : Averages.Mean (fun a b => (a + b) / 2 : NNReal → NNReal → NNReal)
    ((↑) : NNReal → ℝ) 0 1 := ⟨fun h => NNReal.coe_injective h, fun _ _ => by push_cast; rfl, zero_ne_one⟩

theorem well_defined : Binary.WellDefined (fun a b => (a + b) / 2 : NNReal → NNReal → NNReal) :=
  Averages.wellDefined

theorem closed : Binary.Closed (fun a b => (a + b) / 2 : NNReal → NNReal → NNReal) :=
  Averages.closed

theorem unital : ¬ Binary.Unital (fun a b => (a + b) / 2 : NNReal → NNReal → NNReal) :=
  halfway.not_unital

theorem left_unital : ¬ Binary.LeftUnital (fun a b => (a + b) / 2 : NNReal → NNReal → NNReal) :=
  halfway.not_leftUnital

theorem right_unital : ¬ Binary.RightUnital (fun a b => (a + b) / 2 : NNReal → NNReal → NNReal) :=
  halfway.not_rightUnital

theorem inversible : ¬ Binary.Inversible (fun a b => (a + b) / 2 : NNReal → NNReal → NNReal) :=
  halfway.not_inversible

theorem left_inversible :
    ¬ Binary.LeftInversible (fun a b => (a + b) / 2 : NNReal → NNReal → NNReal) :=
  halfway.not_leftInversible

theorem right_inversible :
    ¬ Binary.RightInversible (fun a b => (a + b) / 2 : NNReal → NNReal → NNReal) :=
  halfway.not_rightInversible

theorem weakly_inversible :
    ¬ Binary.WeaklyInversible (fun a b => (a + b) / 2 : NNReal → NNReal → NNReal) :=
  halfway.not_weaklyInversible

theorem regular : Binary.Regular (fun a b => (a + b) / 2 : NNReal → NNReal → NNReal) :=
  Averages.regular halfway.average

theorem uniquely_regular :
    Binary.UniquelyRegular (fun a b => (a + b) / 2 : NNReal → NNReal → NNReal) :=
  halfway.uniquelyRegular

theorem left_cancellative :
    Binary.LeftCancellative (fun a b => (a + b) / 2 : NNReal → NNReal → NNReal) :=
  halfway.leftCancellative

theorem right_cancellative :
    Binary.RightCancellative (fun a b => (a + b) / 2 : NNReal → NNReal → NNReal) :=
  halfway.rightCancellative

theorem associative : ¬ Binary.Associative (fun a b => (a + b) / 2 : NNReal → NNReal → NNReal) :=
  halfway.not_associative

theorem flexible : Binary.Flexible (fun a b => (a + b) / 2 : NNReal → NNReal → NNReal) :=
  Averages.flexible halfway.average

theorem commutative : Binary.Commutative (fun a b => (a + b) / 2 : NNReal → NNReal → NNReal) :=
  Averages.commutative halfway.average

theorem centerless : ¬ Binary.Centerless (fun a b => (a + b) / 2 : NNReal → NNReal → NNReal) :=
  halfway.not_centerless

theorem anticommutative :
    ¬ Binary.Anticommutative (fun a b => (a + b) / 2 : NNReal → NNReal → NNReal) :=
  halfway.not_anticommutative

theorem left_anticommutative :
    ¬ Binary.LeftAnticommutative (fun a b => (a + b) / 2 : NNReal → NNReal → NNReal) :=
  halfway.not_leftAnticommutative

theorem right_anticommutative :
    ¬ Binary.RightAnticommutative (fun a b => (a + b) / 2 : NNReal → NNReal → NNReal) :=
  halfway.not_rightAnticommutative

theorem absorbant : ¬ Binary.Absorbant (fun a b => (a + b) / 2 : NNReal → NNReal → NNReal) :=
  halfway.not_absorbant

theorem left_absorbant :
    ¬ Binary.LeftAbsorbant (fun a b => (a + b) / 2 : NNReal → NNReal → NNReal) :=
  halfway.not_leftAbsorbant

theorem right_absorbant :
    ¬ Binary.RightAbsorbant (fun a b => (a + b) / 2 : NNReal → NNReal → NNReal) :=
  halfway.not_rightAbsorbant

theorem idempotent : Binary.Idempotent (fun a b => (a + b) / 2 : NNReal → NNReal → NNReal) :=
  Averages.idempotent halfway.average

theorem conservative : ¬ Binary.Conservative (fun a b => (a + b) / 2 : NNReal → NNReal → NNReal) :=
  halfway.not_conservative

theorem unipotent : ¬ Binary.Unipotent (fun a b => (a + b) / 2 : NNReal → NNReal → NNReal) :=
  halfway.not_unipotent

theorem periodic : ¬ Binary.Periodic (fun a b => (a + b) / 2 : NNReal → NNReal → NNReal) :=
  halfway.not_periodic

theorem left_zeropotent :
    ¬ Binary.LeftZeropotent (fun a b => (a + b) / 2 : NNReal → NNReal → NNReal) :=
  halfway.not_leftZeropotent

theorem right_zeropotent :
    ¬ Binary.RightZeropotent (fun a b => (a + b) / 2 : NNReal → NNReal → NNReal) :=
  halfway.not_rightZeropotent

theorem left_unar : ¬ Binary.LeftUnar (fun a b => (a + b) / 2 : NNReal → NNReal → NNReal) :=
  halfway.not_leftUnar

theorem right_unar : ¬ Binary.RightUnar (fun a b => (a + b) / 2 : NNReal → NNReal → NNReal) :=
  halfway.not_rightUnar

theorem left_zero : ¬ Binary.LeftZero (fun a b => (a + b) / 2 : NNReal → NNReal → NNReal) :=
  halfway.not_leftZero

theorem right_zero : ¬ Binary.RightZero (fun a b => (a + b) / 2 : NNReal → NNReal → NNReal) :=
  halfway.not_rightZero

theorem left_autodistributive :
    Binary.LeftAutodistributive (fun a b => (a + b) / 2 : NNReal → NNReal → NNReal) :=
  Averages.leftAutodistributive halfway.average

theorem right_autodistributive :
    Binary.RightAutodistributive (fun a b => (a + b) / 2 : NNReal → NNReal → NNReal) :=
  Averages.rightAutodistributive halfway.average

theorem moufang : ¬ Binary.Moufang (fun a b => (a + b) / 2 : NNReal → NNReal → NNReal) :=
  halfway.not_moufang

theorem left_alternative :
    ¬ Binary.LeftAlternative (fun a b => (a + b) / 2 : NNReal → NNReal → NNReal) :=
  halfway.not_leftAlternative

theorem right_alternative :
    ¬ Binary.RightAlternative (fun a b => (a + b) / 2 : NNReal → NNReal → NNReal) :=
  halfway.not_rightAlternative

theorem left_semimedial :
    Binary.LeftSemimedial (fun a b => (a + b) / 2 : NNReal → NNReal → NNReal) :=
  Averages.leftSemimedial halfway.average

theorem right_semimedial :
    Binary.RightSemimedial (fun a b => (a + b) / 2 : NNReal → NNReal → NNReal) :=
  Averages.rightSemimedial halfway.average

theorem medial : Binary.Medial (fun a b => (a + b) / 2 : NNReal → NNReal → NNReal) :=
  Averages.medial halfway.average

theorem jordan_identity :
    Binary.JordanIdentity (fun a b => (a + b) / 2 : NNReal → NNReal → NNReal) :=
  Averages.jordanIdentity halfway.average

theorem central : ¬ Binary.Central (fun a b => (a + b) / 2 : NNReal → NNReal → NNReal) :=
  halfway.not_central

theorem left_divisible :
    ¬ Binary.LeftDivisible (fun a b => (a + b) / 2 : NNReal → NNReal → NNReal) :=
  halfway.not_leftDivisible (a := 1) (b := 0) fun x h => by
  have := NNReal.coe_nonneg x; rw [NNReal.coe_zero, NNReal.coe_one] at h; linarith

theorem right_divisible :
    ¬ Binary.RightDivisible (fun a b => (a + b) / 2 : NNReal → NNReal → NNReal) :=
  halfway.not_rightDivisible (a := 1) (b := 0) fun x h => by
  have := NNReal.coe_nonneg x; rw [NNReal.coe_zero, NNReal.coe_one] at h; linarith

theorem rigid : ¬ Binary.Rigid (fun a b => (a + b) / 2 : NNReal → NNReal → NNReal) :=
  Symmetries.not_rigid_pair (2 * ·) (· / 2) (fun a => mul_div_cancel_left₀ a two_ne_zero) (fun a => mul_div_cancel₀ a two_ne_zero)
  (fun a b => by ring) (a := 1) (by norm_num)

end binary.real_nonneg.mean
