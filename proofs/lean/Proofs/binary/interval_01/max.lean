import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Odbas.RealSymmetries
import Odbas.Symmetries
import Odbas.UnitInterval

/-! ([0;1], max) -/

namespace binary.interval_01.max
open Odbas Odbas.UnitInterval

theorem well_defined :
    Binary.WellDefined (max : {x : ℝ // 0 ≤ x ∧ x ≤ 1} → {x : ℝ // 0 ≤ x ∧ x ≤ 1} → {x : ℝ // 0 ≤ x ∧ x ≤ 1}) :=
  Bounded.wellDefined max_bounded

theorem closed :
    Binary.Closed (max : {x : ℝ // 0 ≤ x ∧ x ≤ 1} → {x : ℝ // 0 ≤ x ∧ x ≤ 1} → {x : ℝ // 0 ≤ x ∧ x ≤ 1}) :=
  Bounded.closed max_bounded

theorem unital :
    Binary.Unital (max : {x : ℝ // 0 ≤ x ∧ x ≤ 1} → {x : ℝ // 0 ≤ x ∧ x ≤ 1} → {x : ℝ // 0 ≤ x ∧ x ≤ 1}) :=
  Bounded.unital max_bounded

theorem left_inversible :
    ¬ Binary.LeftInversible (max : {x : ℝ // 0 ≤ x ∧ x ≤ 1} → {x : ℝ // 0 ≤ x ∧ x ≤ 1} → {x : ℝ // 0 ≤ x ∧ x ≤ 1}) :=
  Bounded.not_leftInversible max_bounded ne.symm

theorem right_inversible :
    ¬ Binary.RightInversible (max : {x : ℝ // 0 ≤ x ∧ x ≤ 1} → {x : ℝ // 0 ≤ x ∧ x ≤ 1} → {x : ℝ // 0 ≤ x ∧ x ≤ 1}) :=
  Bounded.not_rightInversible max_bounded ne.symm

theorem weakly_inversible :
    ¬ Binary.WeaklyInversible (max : {x : ℝ // 0 ≤ x ∧ x ≤ 1} → {x : ℝ // 0 ≤ x ∧ x ≤ 1} → {x : ℝ // 0 ≤ x ∧ x ≤ 1}) :=
  Bounded.not_weaklyInversible max_bounded ne.symm

theorem uniquely_regular :
    Binary.UniquelyRegular (max : {x : ℝ // 0 ≤ x ∧ x ≤ 1} → {x : ℝ // 0 ≤ x ∧ x ≤ 1} → {x : ℝ // 0 ≤ x ∧ x ≤ 1}) :=
  Bounded.uniquelyRegular max_bounded

theorem left_cancellative :
    ¬ Binary.LeftCancellative (max : {x : ℝ // 0 ≤ x ∧ x ≤ 1} → {x : ℝ // 0 ≤ x ∧ x ≤ 1} → {x : ℝ // 0 ≤ x ∧ x ≤ 1}) :=
  Bounded.not_leftCancellative max_bounded ne.symm

theorem right_cancellative :
    ¬ Binary.RightCancellative (max : {x : ℝ // 0 ≤ x ∧ x ≤ 1} → {x : ℝ // 0 ≤ x ∧ x ≤ 1} → {x : ℝ // 0 ≤ x ∧ x ≤ 1}) :=
  Bounded.not_rightCancellative max_bounded ne.symm

theorem associative :
    Binary.Associative (max : {x : ℝ // 0 ≤ x ∧ x ≤ 1} → {x : ℝ // 0 ≤ x ∧ x ≤ 1} → {x : ℝ // 0 ≤ x ∧ x ≤ 1}) :=
  Bounded.associative max_bounded

theorem commutative :
    Binary.Commutative (max : {x : ℝ // 0 ≤ x ∧ x ≤ 1} → {x : ℝ // 0 ≤ x ∧ x ≤ 1} → {x : ℝ // 0 ≤ x ∧ x ≤ 1}) :=
  Bounded.commutative max_bounded

theorem centerless :
    ¬ Binary.Centerless (max : {x : ℝ // 0 ≤ x ∧ x ≤ 1} → {x : ℝ // 0 ≤ x ∧ x ≤ 1} → {x : ℝ // 0 ≤ x ∧ x ≤ 1}) :=
  Bounded.not_centerless max_bounded ne.symm

theorem anticommutative :
    ¬ Binary.Anticommutative (max : {x : ℝ // 0 ≤ x ∧ x ≤ 1} → {x : ℝ // 0 ≤ x ∧ x ≤ 1} → {x : ℝ // 0 ≤ x ∧ x ≤ 1}) :=
  Bounded.not_anticommutative max_bounded ne.symm

theorem left_anticommutative :
    ¬ Binary.LeftAnticommutative (max : {x : ℝ // 0 ≤ x ∧ x ≤ 1} → {x : ℝ // 0 ≤ x ∧ x ≤ 1} → {x : ℝ // 0 ≤ x ∧ x ≤ 1}) :=
  Bounded.not_leftAnticommutative max_bounded ne.symm

theorem right_anticommutative :
    ¬ Binary.RightAnticommutative (max : {x : ℝ // 0 ≤ x ∧ x ≤ 1} → {x : ℝ // 0 ≤ x ∧ x ≤ 1} → {x : ℝ // 0 ≤ x ∧ x ≤ 1}) :=
  Bounded.not_rightAnticommutative max_bounded ne.symm

theorem absorbant :
    Binary.Absorbant (max : {x : ℝ // 0 ≤ x ∧ x ≤ 1} → {x : ℝ // 0 ≤ x ∧ x ≤ 1} → {x : ℝ // 0 ≤ x ∧ x ≤ 1}) :=
  Bounded.absorbant max_bounded

theorem idempotent :
    Binary.Idempotent (max : {x : ℝ // 0 ≤ x ∧ x ≤ 1} → {x : ℝ // 0 ≤ x ∧ x ≤ 1} → {x : ℝ // 0 ≤ x ∧ x ≤ 1}) :=
  Bounded.idempotent max_bounded

theorem unipotent :
    ¬ Binary.Unipotent (max : {x : ℝ // 0 ≤ x ∧ x ≤ 1} → {x : ℝ // 0 ≤ x ∧ x ≤ 1} → {x : ℝ // 0 ≤ x ∧ x ≤ 1}) :=
  Bounded.not_unipotent max_bounded ne.symm

theorem periodic :
    ¬ Binary.Periodic (max : {x : ℝ // 0 ≤ x ∧ x ≤ 1} → {x : ℝ // 0 ≤ x ∧ x ≤ 1} → {x : ℝ // 0 ≤ x ∧ x ≤ 1}) :=
  Bounded.not_periodic max_bounded ne.symm

theorem left_zeropotent :
    ¬ Binary.LeftZeropotent (max : {x : ℝ // 0 ≤ x ∧ x ≤ 1} → {x : ℝ // 0 ≤ x ∧ x ≤ 1} → {x : ℝ // 0 ≤ x ∧ x ≤ 1}) :=
  Bounded.not_leftZeropotent max_bounded ne.symm

theorem right_zeropotent :
    ¬ Binary.RightZeropotent (max : {x : ℝ // 0 ≤ x ∧ x ≤ 1} → {x : ℝ // 0 ≤ x ∧ x ≤ 1} → {x : ℝ // 0 ≤ x ∧ x ≤ 1}) :=
  Bounded.not_rightZeropotent max_bounded ne.symm

theorem left_unar :
    ¬ Binary.LeftUnar (max : {x : ℝ // 0 ≤ x ∧ x ≤ 1} → {x : ℝ // 0 ≤ x ∧ x ≤ 1} → {x : ℝ // 0 ≤ x ∧ x ≤ 1}) :=
  Bounded.not_leftUnar max_bounded ne.symm

theorem right_unar :
    ¬ Binary.RightUnar (max : {x : ℝ // 0 ≤ x ∧ x ≤ 1} → {x : ℝ // 0 ≤ x ∧ x ≤ 1} → {x : ℝ // 0 ≤ x ∧ x ≤ 1}) :=
  Bounded.not_rightUnar max_bounded ne.symm

theorem left_zero :
    ¬ Binary.LeftZero (max : {x : ℝ // 0 ≤ x ∧ x ≤ 1} → {x : ℝ // 0 ≤ x ∧ x ≤ 1} → {x : ℝ // 0 ≤ x ∧ x ≤ 1}) :=
  Bounded.not_leftZero max_bounded ne.symm

theorem right_zero :
    ¬ Binary.RightZero (max : {x : ℝ // 0 ≤ x ∧ x ≤ 1} → {x : ℝ // 0 ≤ x ∧ x ≤ 1} → {x : ℝ // 0 ≤ x ∧ x ≤ 1}) :=
  Bounded.not_rightZero max_bounded ne.symm

theorem left_autodistributive :
    Binary.LeftAutodistributive (max : {x : ℝ // 0 ≤ x ∧ x ≤ 1} → {x : ℝ // 0 ≤ x ∧ x ≤ 1} → {x : ℝ // 0 ≤ x ∧ x ≤ 1}) :=
  Bounded.leftAutodistributive max_bounded

theorem medial :
    Binary.Medial (max : {x : ℝ // 0 ≤ x ∧ x ≤ 1} → {x : ℝ // 0 ≤ x ∧ x ≤ 1} → {x : ℝ // 0 ≤ x ∧ x ≤ 1}) :=
  Bounded.medial max_bounded

theorem central :
    ¬ Binary.Central (max : {x : ℝ // 0 ≤ x ∧ x ≤ 1} → {x : ℝ // 0 ≤ x ∧ x ≤ 1} → {x : ℝ // 0 ≤ x ∧ x ≤ 1}) :=
  Bounded.not_central max_bounded ne.symm

theorem left_divisible :
    ¬ Binary.LeftDivisible (max : {x : ℝ // 0 ≤ x ∧ x ≤ 1} → {x : ℝ // 0 ≤ x ∧ x ≤ 1} → {x : ℝ // 0 ≤ x ∧ x ≤ 1}) :=
  Bounded.not_leftDivisible max_bounded ne.symm

theorem right_divisible :
    ¬ Binary.RightDivisible (max : {x : ℝ // 0 ≤ x ∧ x ≤ 1} → {x : ℝ // 0 ≤ x ∧ x ≤ 1} → {x : ℝ // 0 ≤ x ∧ x ≤ 1}) :=
  Bounded.not_rightDivisible max_bounded ne.symm

theorem conservative :
    Binary.Conservative (max : {x : ℝ // 0 ≤ x ∧ x ≤ 1} → {x : ℝ // 0 ≤ x ∧ x ≤ 1} → {x : ℝ // 0 ≤ x ∧ x ≤ 1}) :=
  max_choice

theorem rigid :
    ¬ Binary.Rigid (max : {x : ℝ // 0 ≤ x ∧ x ≤ 1} → {x : ℝ // 0 ≤ x ∧ x ≤ 1} → {x : ℝ // 0 ≤ x ∧ x ≤ 1}) :=
  Symmetries.unit_max

end binary.interval_01.max
