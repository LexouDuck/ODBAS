import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Odbas.GeometricMeans
import Odbas.NearMisses
import Odbas.Symmetries

/-! (ℝ⁺, mean_G) -/

namespace binary.real_nonneg.mean_geometric
open Odbas

private theorem geometric : Averages.Zeroed (fun a b => NNReal.sqrt (a * b) : NNReal → NNReal → NNReal) 0 1 2 :=
  GeometricMeans.Geometric.zeroed (v := ((↑) : NNReal → ℝ))
    ⟨fun h => NNReal.coe_injective h, fun _ _ => by rw [Real.coe_sqrt, NNReal.coe_mul]⟩
    NNReal.coe_nonneg NNReal.coe_zero one_ne_zero two_ne_zero (by norm_num)

theorem well_defined :
    Binary.WellDefined (fun a b => NNReal.sqrt (a * b) : NNReal → NNReal → NNReal) :=
  Averages.wellDefined

theorem closed : Binary.Closed (fun a b => NNReal.sqrt (a * b) : NNReal → NNReal → NNReal) :=
  Averages.closed

theorem unital : ¬ Binary.Unital (fun a b => NNReal.sqrt (a * b) : NNReal → NNReal → NNReal) :=
  geometric.not_unital

theorem left_unital :
    ¬ Binary.LeftUnital (fun a b => NNReal.sqrt (a * b) : NNReal → NNReal → NNReal) :=
  geometric.not_leftUnital

theorem right_unital :
    ¬ Binary.RightUnital (fun a b => NNReal.sqrt (a * b) : NNReal → NNReal → NNReal) :=
  geometric.not_rightUnital

theorem inversible :
    ¬ Binary.Inversible (fun a b => NNReal.sqrt (a * b) : NNReal → NNReal → NNReal) :=
  geometric.not_inversible

theorem left_inversible :
    ¬ Binary.LeftInversible (fun a b => NNReal.sqrt (a * b) : NNReal → NNReal → NNReal) :=
  geometric.not_leftInversible

theorem right_inversible :
    ¬ Binary.RightInversible (fun a b => NNReal.sqrt (a * b) : NNReal → NNReal → NNReal) :=
  geometric.not_rightInversible

theorem weakly_inversible :
    ¬ Binary.WeaklyInversible (fun a b => NNReal.sqrt (a * b) : NNReal → NNReal → NNReal) :=
  geometric.not_weaklyInversible

theorem regular : Binary.Regular (fun a b => NNReal.sqrt (a * b) : NNReal → NNReal → NNReal) :=
  Averages.regular geometric.average

theorem uniquely_regular :
    Binary.UniquelyRegular (fun a b => NNReal.sqrt (a * b) : NNReal → NNReal → NNReal) :=
  geometric.uniquelyRegular

theorem left_cancellative :
    ¬ Binary.LeftCancellative (fun a b => NNReal.sqrt (a * b) : NNReal → NNReal → NNReal) :=
  geometric.not_leftCancellative

theorem left_cancellative_except :
    Binary.Except.LeftCancellative (fun a b => NNReal.sqrt (a * b) : NNReal → NNReal → NNReal) 0 :=
  fun _ _ _ h _ _ => geometric.cancel h

theorem right_cancellative :
    ¬ Binary.RightCancellative (fun a b => NNReal.sqrt (a * b) : NNReal → NNReal → NNReal) :=
  geometric.not_rightCancellative

theorem right_cancellative_except :
    Binary.Except.RightCancellative (fun a b => NNReal.sqrt (a * b) : NNReal → NNReal → NNReal) 0 :=
  fun a b c h _ _ k => geometric.cancel h <|
  (geometric.average.commutative a b).trans (k.trans (geometric.average.commutative c a))

theorem associative :
    ¬ Binary.Associative (fun a b => NNReal.sqrt (a * b) : NNReal → NNReal → NNReal) :=
  geometric.not_associative

theorem flexible : Binary.Flexible (fun a b => NNReal.sqrt (a * b) : NNReal → NNReal → NNReal) :=
  Averages.flexible geometric.average

theorem commutative :
    Binary.Commutative (fun a b => NNReal.sqrt (a * b) : NNReal → NNReal → NNReal) :=
  Averages.commutative geometric.average

theorem centerless :
    ¬ Binary.Centerless (fun a b => NNReal.sqrt (a * b) : NNReal → NNReal → NNReal) :=
  geometric.not_centerless

theorem anticommutative :
    ¬ Binary.Anticommutative (fun a b => NNReal.sqrt (a * b) : NNReal → NNReal → NNReal) :=
  geometric.not_anticommutative

theorem left_anticommutative :
    ¬ Binary.LeftAnticommutative (fun a b => NNReal.sqrt (a * b) : NNReal → NNReal → NNReal) :=
  geometric.not_leftAnticommutative

theorem right_anticommutative :
    ¬ Binary.RightAnticommutative (fun a b => NNReal.sqrt (a * b) : NNReal → NNReal → NNReal) :=
  geometric.not_rightAnticommutative

theorem absorbant : Binary.Absorbant (fun a b => NNReal.sqrt (a * b) : NNReal → NNReal → NNReal) :=
  geometric.absorbant

theorem left_absorbant :
    Binary.LeftAbsorbant (fun a b => NNReal.sqrt (a * b) : NNReal → NNReal → NNReal) :=
  geometric.leftAbsorbant

theorem right_absorbant :
    Binary.RightAbsorbant (fun a b => NNReal.sqrt (a * b) : NNReal → NNReal → NNReal) :=
  geometric.rightAbsorbant

theorem idempotent :
    Binary.Idempotent (fun a b => NNReal.sqrt (a * b) : NNReal → NNReal → NNReal) :=
  Averages.idempotent geometric.average

theorem conservative :
    ¬ Binary.Conservative (fun a b => NNReal.sqrt (a * b) : NNReal → NNReal → NNReal) :=
  geometric.not_conservative

theorem unipotent :
    ¬ Binary.Unipotent (fun a b => NNReal.sqrt (a * b) : NNReal → NNReal → NNReal) :=
  geometric.not_unipotent

theorem periodic : ¬ Binary.Periodic (fun a b => NNReal.sqrt (a * b) : NNReal → NNReal → NNReal) :=
  geometric.not_periodic

theorem left_zeropotent :
    ¬ Binary.LeftZeropotent (fun a b => NNReal.sqrt (a * b) : NNReal → NNReal → NNReal) :=
  geometric.not_leftZeropotent

theorem right_zeropotent :
    ¬ Binary.RightZeropotent (fun a b => NNReal.sqrt (a * b) : NNReal → NNReal → NNReal) :=
  geometric.not_rightZeropotent

theorem left_unar :
    ¬ Binary.LeftUnar (fun a b => NNReal.sqrt (a * b) : NNReal → NNReal → NNReal) :=
  geometric.not_leftUnar

theorem right_unar :
    ¬ Binary.RightUnar (fun a b => NNReal.sqrt (a * b) : NNReal → NNReal → NNReal) :=
  geometric.not_rightUnar

theorem left_zero :
    ¬ Binary.LeftZero (fun a b => NNReal.sqrt (a * b) : NNReal → NNReal → NNReal) :=
  geometric.not_leftZero

theorem right_zero :
    ¬ Binary.RightZero (fun a b => NNReal.sqrt (a * b) : NNReal → NNReal → NNReal) :=
  geometric.not_rightZero

theorem left_autodistributive :
    Binary.LeftAutodistributive (fun a b => NNReal.sqrt (a * b) : NNReal → NNReal → NNReal) :=
  Averages.leftAutodistributive geometric.average

theorem right_autodistributive :
    Binary.RightAutodistributive (fun a b => NNReal.sqrt (a * b) : NNReal → NNReal → NNReal) :=
  Averages.rightAutodistributive geometric.average

theorem moufang : ¬ Binary.Moufang (fun a b => NNReal.sqrt (a * b) : NNReal → NNReal → NNReal) :=
  geometric.not_moufang

theorem left_alternative :
    ¬ Binary.LeftAlternative (fun a b => NNReal.sqrt (a * b) : NNReal → NNReal → NNReal) :=
  geometric.not_leftAlternative

theorem right_alternative :
    ¬ Binary.RightAlternative (fun a b => NNReal.sqrt (a * b) : NNReal → NNReal → NNReal) :=
  geometric.not_rightAlternative

theorem left_semimedial :
    Binary.LeftSemimedial (fun a b => NNReal.sqrt (a * b) : NNReal → NNReal → NNReal) :=
  Averages.leftSemimedial geometric.average

theorem right_semimedial :
    Binary.RightSemimedial (fun a b => NNReal.sqrt (a * b) : NNReal → NNReal → NNReal) :=
  Averages.rightSemimedial geometric.average

theorem medial : Binary.Medial (fun a b => NNReal.sqrt (a * b) : NNReal → NNReal → NNReal) :=
  Averages.medial geometric.average

theorem jordan_identity :
    Binary.JordanIdentity (fun a b => NNReal.sqrt (a * b) : NNReal → NNReal → NNReal) :=
  Averages.jordanIdentity geometric.average

theorem central : ¬ Binary.Central (fun a b => NNReal.sqrt (a * b) : NNReal → NNReal → NNReal) :=
  geometric.not_central

theorem left_divisible :
    ¬ Binary.LeftDivisible (fun a b => NNReal.sqrt (a * b) : NNReal → NNReal → NNReal) :=
  geometric.not_leftDivisible

theorem right_divisible :
    ¬ Binary.RightDivisible (fun a b => NNReal.sqrt (a * b) : NNReal → NNReal → NNReal) :=
  geometric.not_rightDivisible

theorem left_regular :
    ¬ Binary.LeftRegular (fun a b => NNReal.sqrt (a * b) : NNReal → NNReal → NNReal) :=
  fun h => by
  have h := h 2 1
  norm_num at h

theorem rigid : ¬ Binary.Rigid (fun a b => NNReal.sqrt (a * b) : NNReal → NNReal → NNReal) :=
  Symmetries.not_rigid (·⁻¹) inv_inv (fun a b => by show (NNReal.sqrt (a * b))⁻¹ = NNReal.sqrt (a⁻¹ * b⁻¹); rw [← mul_inv, NNReal.sqrt_inv]) (a := 2) fun h => by
    have h := congrArg (· * 2) h; norm_num at h

end binary.real_nonneg.mean_geometric
