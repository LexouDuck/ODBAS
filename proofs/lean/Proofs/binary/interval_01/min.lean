import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Odbas.RealSymmetries
import Odbas.Symmetries
import Odbas.UnitInterval

/-! ([0;1], min) -/

namespace binary.interval_01.min
open Odbas Odbas.UnitInterval

theorem well_defined :
    Binary.WellDefined (min : {x : ℝ // 0 ≤ x ∧ x ≤ 1} → {x : ℝ // 0 ≤ x ∧ x ≤ 1} → {x : ℝ // 0 ≤ x ∧ x ≤ 1}) :=
  Bounded.wellDefined min_bounded

theorem closed :
    Binary.Closed (min : {x : ℝ // 0 ≤ x ∧ x ≤ 1} → {x : ℝ // 0 ≤ x ∧ x ≤ 1} → {x : ℝ // 0 ≤ x ∧ x ≤ 1}) :=
  Bounded.closed min_bounded

theorem unital :
    Binary.Unital (min : {x : ℝ // 0 ≤ x ∧ x ≤ 1} → {x : ℝ // 0 ≤ x ∧ x ≤ 1} → {x : ℝ // 0 ≤ x ∧ x ≤ 1}) :=
  Bounded.unital min_bounded

theorem left_inversible :
    ¬ Binary.LeftInversible (min : {x : ℝ // 0 ≤ x ∧ x ≤ 1} → {x : ℝ // 0 ≤ x ∧ x ≤ 1} → {x : ℝ // 0 ≤ x ∧ x ≤ 1}) :=
  Bounded.not_leftInversible min_bounded ne

theorem right_inversible :
    ¬ Binary.RightInversible (min : {x : ℝ // 0 ≤ x ∧ x ≤ 1} → {x : ℝ // 0 ≤ x ∧ x ≤ 1} → {x : ℝ // 0 ≤ x ∧ x ≤ 1}) :=
  Bounded.not_rightInversible min_bounded ne

theorem weakly_inversible :
    ¬ Binary.WeaklyInversible (min : {x : ℝ // 0 ≤ x ∧ x ≤ 1} → {x : ℝ // 0 ≤ x ∧ x ≤ 1} → {x : ℝ // 0 ≤ x ∧ x ≤ 1}) :=
  Bounded.not_weaklyInversible min_bounded ne

theorem uniquely_regular :
    Binary.UniquelyRegular (min : {x : ℝ // 0 ≤ x ∧ x ≤ 1} → {x : ℝ // 0 ≤ x ∧ x ≤ 1} → {x : ℝ // 0 ≤ x ∧ x ≤ 1}) :=
  Bounded.uniquelyRegular min_bounded

theorem left_cancellative :
    ¬ Binary.LeftCancellative (min : {x : ℝ // 0 ≤ x ∧ x ≤ 1} → {x : ℝ // 0 ≤ x ∧ x ≤ 1} → {x : ℝ // 0 ≤ x ∧ x ≤ 1}) :=
  Bounded.not_leftCancellative min_bounded ne

theorem right_cancellative :
    ¬ Binary.RightCancellative (min : {x : ℝ // 0 ≤ x ∧ x ≤ 1} → {x : ℝ // 0 ≤ x ∧ x ≤ 1} → {x : ℝ // 0 ≤ x ∧ x ≤ 1}) :=
  Bounded.not_rightCancellative min_bounded ne

theorem associative :
    Binary.Associative (min : {x : ℝ // 0 ≤ x ∧ x ≤ 1} → {x : ℝ // 0 ≤ x ∧ x ≤ 1} → {x : ℝ // 0 ≤ x ∧ x ≤ 1}) :=
  Bounded.associative min_bounded

theorem commutative :
    Binary.Commutative (min : {x : ℝ // 0 ≤ x ∧ x ≤ 1} → {x : ℝ // 0 ≤ x ∧ x ≤ 1} → {x : ℝ // 0 ≤ x ∧ x ≤ 1}) :=
  Bounded.commutative min_bounded

theorem centerless :
    ¬ Binary.Centerless (min : {x : ℝ // 0 ≤ x ∧ x ≤ 1} → {x : ℝ // 0 ≤ x ∧ x ≤ 1} → {x : ℝ // 0 ≤ x ∧ x ≤ 1}) :=
  Bounded.not_centerless min_bounded ne

theorem anticommutative :
    ¬ Binary.Anticommutative (min : {x : ℝ // 0 ≤ x ∧ x ≤ 1} → {x : ℝ // 0 ≤ x ∧ x ≤ 1} → {x : ℝ // 0 ≤ x ∧ x ≤ 1}) :=
  Bounded.not_anticommutative min_bounded ne

theorem left_anticommutative :
    ¬ Binary.LeftAnticommutative (min : {x : ℝ // 0 ≤ x ∧ x ≤ 1} → {x : ℝ // 0 ≤ x ∧ x ≤ 1} → {x : ℝ // 0 ≤ x ∧ x ≤ 1}) :=
  Bounded.not_leftAnticommutative min_bounded ne

theorem right_anticommutative :
    ¬ Binary.RightAnticommutative (min : {x : ℝ // 0 ≤ x ∧ x ≤ 1} → {x : ℝ // 0 ≤ x ∧ x ≤ 1} → {x : ℝ // 0 ≤ x ∧ x ≤ 1}) :=
  Bounded.not_rightAnticommutative min_bounded ne

theorem absorbant :
    Binary.Absorbant (min : {x : ℝ // 0 ≤ x ∧ x ≤ 1} → {x : ℝ // 0 ≤ x ∧ x ≤ 1} → {x : ℝ // 0 ≤ x ∧ x ≤ 1}) :=
  Bounded.absorbant min_bounded

theorem idempotent :
    Binary.Idempotent (min : {x : ℝ // 0 ≤ x ∧ x ≤ 1} → {x : ℝ // 0 ≤ x ∧ x ≤ 1} → {x : ℝ // 0 ≤ x ∧ x ≤ 1}) :=
  Bounded.idempotent min_bounded

theorem unipotent :
    ¬ Binary.Unipotent (min : {x : ℝ // 0 ≤ x ∧ x ≤ 1} → {x : ℝ // 0 ≤ x ∧ x ≤ 1} → {x : ℝ // 0 ≤ x ∧ x ≤ 1}) :=
  Bounded.not_unipotent min_bounded ne

theorem periodic :
    ¬ Binary.Periodic (min : {x : ℝ // 0 ≤ x ∧ x ≤ 1} → {x : ℝ // 0 ≤ x ∧ x ≤ 1} → {x : ℝ // 0 ≤ x ∧ x ≤ 1}) :=
  Bounded.not_periodic min_bounded ne

theorem left_zeropotent :
    ¬ Binary.LeftZeropotent (min : {x : ℝ // 0 ≤ x ∧ x ≤ 1} → {x : ℝ // 0 ≤ x ∧ x ≤ 1} → {x : ℝ // 0 ≤ x ∧ x ≤ 1}) :=
  Bounded.not_leftZeropotent min_bounded ne

theorem right_zeropotent :
    ¬ Binary.RightZeropotent (min : {x : ℝ // 0 ≤ x ∧ x ≤ 1} → {x : ℝ // 0 ≤ x ∧ x ≤ 1} → {x : ℝ // 0 ≤ x ∧ x ≤ 1}) :=
  Bounded.not_rightZeropotent min_bounded ne

theorem left_unar :
    ¬ Binary.LeftUnar (min : {x : ℝ // 0 ≤ x ∧ x ≤ 1} → {x : ℝ // 0 ≤ x ∧ x ≤ 1} → {x : ℝ // 0 ≤ x ∧ x ≤ 1}) :=
  Bounded.not_leftUnar min_bounded ne

theorem right_unar :
    ¬ Binary.RightUnar (min : {x : ℝ // 0 ≤ x ∧ x ≤ 1} → {x : ℝ // 0 ≤ x ∧ x ≤ 1} → {x : ℝ // 0 ≤ x ∧ x ≤ 1}) :=
  Bounded.not_rightUnar min_bounded ne

theorem left_zero :
    ¬ Binary.LeftZero (min : {x : ℝ // 0 ≤ x ∧ x ≤ 1} → {x : ℝ // 0 ≤ x ∧ x ≤ 1} → {x : ℝ // 0 ≤ x ∧ x ≤ 1}) :=
  Bounded.not_leftZero min_bounded ne

theorem right_zero :
    ¬ Binary.RightZero (min : {x : ℝ // 0 ≤ x ∧ x ≤ 1} → {x : ℝ // 0 ≤ x ∧ x ≤ 1} → {x : ℝ // 0 ≤ x ∧ x ≤ 1}) :=
  Bounded.not_rightZero min_bounded ne

theorem left_autodistributive :
    Binary.LeftAutodistributive (min : {x : ℝ // 0 ≤ x ∧ x ≤ 1} → {x : ℝ // 0 ≤ x ∧ x ≤ 1} → {x : ℝ // 0 ≤ x ∧ x ≤ 1}) :=
  Bounded.leftAutodistributive min_bounded

theorem medial :
    Binary.Medial (min : {x : ℝ // 0 ≤ x ∧ x ≤ 1} → {x : ℝ // 0 ≤ x ∧ x ≤ 1} → {x : ℝ // 0 ≤ x ∧ x ≤ 1}) :=
  Bounded.medial min_bounded

theorem central :
    ¬ Binary.Central (min : {x : ℝ // 0 ≤ x ∧ x ≤ 1} → {x : ℝ // 0 ≤ x ∧ x ≤ 1} → {x : ℝ // 0 ≤ x ∧ x ≤ 1}) :=
  Bounded.not_central min_bounded ne

theorem left_divisible :
    ¬ Binary.LeftDivisible (min : {x : ℝ // 0 ≤ x ∧ x ≤ 1} → {x : ℝ // 0 ≤ x ∧ x ≤ 1} → {x : ℝ // 0 ≤ x ∧ x ≤ 1}) :=
  Bounded.not_leftDivisible min_bounded ne

theorem right_divisible :
    ¬ Binary.RightDivisible (min : {x : ℝ // 0 ≤ x ∧ x ≤ 1} → {x : ℝ // 0 ≤ x ∧ x ≤ 1} → {x : ℝ // 0 ≤ x ∧ x ≤ 1}) :=
  Bounded.not_rightDivisible min_bounded ne

theorem conservative :
    Binary.Conservative (min : {x : ℝ // 0 ≤ x ∧ x ≤ 1} → {x : ℝ // 0 ≤ x ∧ x ≤ 1} → {x : ℝ // 0 ≤ x ∧ x ≤ 1}) :=
  min_choice

theorem rigid :
    ¬ Binary.Rigid (min : {x : ℝ // 0 ≤ x ∧ x ≤ 1} → {x : ℝ // 0 ≤ x ∧ x ≤ 1} → {x : ℝ // 0 ≤ x ∧ x ≤ 1}) :=
  Symmetries.unit_min

end binary.interval_01.min
