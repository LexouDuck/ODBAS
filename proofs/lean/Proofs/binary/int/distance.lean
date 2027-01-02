import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Odbas.Distances
import Odbas.Symmetries
import Odbas.Terms

/-! (ℤ, dist) -/

namespace binary.int.distance
open Odbas

private theorem far : Distances.Signed (fun a b => ((a - b).natAbs : Int) : Int → Int → Int)
    ((↑) : Int → ℝ) 0 1 (-1) where
  injective h := Int.cast_injective h
  same a b := by
    show (((a - b).natAbs : ℤ) : ℝ) = |(a : ℝ) - b|
    rw [Int.natCast_natAbs]; push_cast; rfl
  zero := Int.cast_zero
  one := Int.cast_one
  minus := by norm_num

theorem well_defined : Binary.WellDefined (fun a b => ((a - b).natAbs : Int) : Int → Int → Int) :=
  far.wellDefined

theorem closed : Binary.Closed (fun a b => ((a - b).natAbs : Int) : Int → Int → Int) := far.closed

theorem unital : ¬ Binary.Unital (fun a b => ((a - b).natAbs : Int) : Int → Int → Int) :=
  far.not_unital

theorem left_unital : ¬ Binary.LeftUnital (fun a b => ((a - b).natAbs : Int) : Int → Int → Int) :=
  far.not_leftUnital

theorem right_unital :
    ¬ Binary.RightUnital (fun a b => ((a - b).natAbs : Int) : Int → Int → Int) :=
  far.not_rightUnital

theorem inversible : ¬ Binary.Inversible (fun a b => ((a - b).natAbs : Int) : Int → Int → Int) :=
  far.not_inversible

theorem left_inversible :
    ¬ Binary.LeftInversible (fun a b => ((a - b).natAbs : Int) : Int → Int → Int) :=
  far.not_leftInversible

theorem right_inversible :
    ¬ Binary.RightInversible (fun a b => ((a - b).natAbs : Int) : Int → Int → Int) :=
  far.not_rightInversible

theorem weakly_inversible :
    ¬ Binary.WeaklyInversible (fun a b => ((a - b).natAbs : Int) : Int → Int → Int) :=
  far.not_weaklyInversible

theorem regular : ¬ Binary.Regular (fun a b => ((a - b).natAbs : Int) : Int → Int → Int) :=
  far.not_regular

theorem uniquely_regular :
    ¬ Binary.UniquelyRegular (fun a b => ((a - b).natAbs : Int) : Int → Int → Int) :=
  far.not_uniquelyRegular

theorem left_cancellative :
    ¬ Binary.LeftCancellative (fun a b => ((a - b).natAbs : Int) : Int → Int → Int) :=
  far.not_leftCancellative

theorem right_cancellative :
    ¬ Binary.RightCancellative (fun a b => ((a - b).natAbs : Int) : Int → Int → Int) :=
  far.not_rightCancellative

theorem associative : ¬ Binary.Associative (fun a b => ((a - b).natAbs : Int) : Int → Int → Int) :=
  far.not_associative

theorem flexible : Binary.Flexible (fun a b => ((a - b).natAbs : Int) : Int → Int → Int) :=
  far.flexible

theorem commutative : Binary.Commutative (fun a b => ((a - b).natAbs : Int) : Int → Int → Int) :=
  far.commutative

theorem centerless : ¬ Binary.Centerless (fun a b => ((a - b).natAbs : Int) : Int → Int → Int) :=
  far.not_centerless

theorem anticommutative :
    ¬ Binary.Anticommutative (fun a b => ((a - b).natAbs : Int) : Int → Int → Int) :=
  far.not_anticommutative

theorem left_anticommutative :
    ¬ Binary.LeftAnticommutative (fun a b => ((a - b).natAbs : Int) : Int → Int → Int) :=
  far.not_leftAnticommutative

theorem right_anticommutative :
    ¬ Binary.RightAnticommutative (fun a b => ((a - b).natAbs : Int) : Int → Int → Int) :=
  far.not_rightAnticommutative

theorem absorbant : ¬ Binary.Absorbant (fun a b => ((a - b).natAbs : Int) : Int → Int → Int) :=
  far.not_absorbant

theorem left_absorbant :
    ¬ Binary.LeftAbsorbant (fun a b => ((a - b).natAbs : Int) : Int → Int → Int) :=
  far.not_leftAbsorbant

theorem right_absorbant :
    ¬ Binary.RightAbsorbant (fun a b => ((a - b).natAbs : Int) : Int → Int → Int) :=
  far.not_rightAbsorbant

theorem idempotent : ¬ Binary.Idempotent (fun a b => ((a - b).natAbs : Int) : Int → Int → Int) :=
  far.not_idempotent

theorem conservative :
    ¬ Binary.Conservative (fun a b => ((a - b).natAbs : Int) : Int → Int → Int) :=
  far.not_conservative

theorem unipotent : Binary.Unipotent (fun a b => ((a - b).natAbs : Int) : Int → Int → Int) :=
  far.unipotent

theorem periodic : ¬ Binary.Periodic (fun a b => ((a - b).natAbs : Int) : Int → Int → Int) :=
  far.not_periodic

theorem left_zeropotent :
    ¬ Binary.LeftZeropotent (fun a b => ((a - b).natAbs : Int) : Int → Int → Int) :=
  far.not_leftZeropotent

theorem right_zeropotent :
    ¬ Binary.RightZeropotent (fun a b => ((a - b).natAbs : Int) : Int → Int → Int) :=
  far.not_rightZeropotent

theorem left_unar : ¬ Binary.LeftUnar (fun a b => ((a - b).natAbs : Int) : Int → Int → Int) :=
  far.not_leftUnar

theorem right_unar : ¬ Binary.RightUnar (fun a b => ((a - b).natAbs : Int) : Int → Int → Int) :=
  far.not_rightUnar

theorem left_zero : ¬ Binary.LeftZero (fun a b => ((a - b).natAbs : Int) : Int → Int → Int) :=
  far.not_leftZero

theorem right_zero : ¬ Binary.RightZero (fun a b => ((a - b).natAbs : Int) : Int → Int → Int) :=
  far.not_rightZero

theorem left_autodistributive :
    ¬ Binary.LeftAutodistributive (fun a b => ((a - b).natAbs : Int) : Int → Int → Int) :=
  far.not_leftAutodistributive

theorem right_autodistributive :
    ¬ Binary.RightAutodistributive (fun a b => ((a - b).natAbs : Int) : Int → Int → Int) :=
  far.not_rightAutodistributive

theorem moufang : ¬ Binary.Moufang (fun a b => ((a - b).natAbs : Int) : Int → Int → Int) :=
  far.not_moufang

theorem left_alternative :
    ¬ Binary.LeftAlternative (fun a b => ((a - b).natAbs : Int) : Int → Int → Int) :=
  far.not_leftAlternative

theorem right_alternative :
    ¬ Binary.RightAlternative (fun a b => ((a - b).natAbs : Int) : Int → Int → Int) :=
  far.not_rightAlternative

theorem power_associative :
    ¬ Binary.PowerAssociative (fun a b => ((a - b).natAbs : Int) : Int → Int → Int) :=
  far.not_powerAssociative

theorem left_semimedial :
    ¬ Binary.LeftSemimedial (fun a b => ((a - b).natAbs : Int) : Int → Int → Int) :=
  far.not_leftSemimedial

theorem right_semimedial :
    ¬ Binary.RightSemimedial (fun a b => ((a - b).natAbs : Int) : Int → Int → Int) :=
  far.not_rightSemimedial

theorem medial : ¬ Binary.Medial (fun a b => ((a - b).natAbs : Int) : Int → Int → Int) :=
  far.not_medial

theorem jordan_identity :
    ¬ Binary.JordanIdentity (fun a b => ((a - b).natAbs : Int) : Int → Int → Int) :=
  far.not_jordanIdentity

theorem central : ¬ Binary.Central (fun a b => ((a - b).natAbs : Int) : Int → Int → Int) :=
  far.not_central

theorem left_divisible :
    ¬ Binary.LeftDivisible (fun a b => ((a - b).natAbs : Int) : Int → Int → Int) :=
  far.not_leftDivisible

theorem right_divisible :
    ¬ Binary.RightDivisible (fun a b => ((a - b).natAbs : Int) : Int → Int → Int) :=
  far.not_rightDivisible

theorem functionally_complete :
    ¬ Binary.FunctionallyComplete (fun a b => ((a - b).natAbs : Int) : Int → Int → Int) :=
  Terms.not_complete_of (z := 0) (b := 1) (by simp) one_ne_zero

theorem rigid : Binary.Rigid (fun a b => ((a - b).natAbs : Int) : Int → Int → Int) :=
  Symmetries.int_distance

end binary.int.distance
