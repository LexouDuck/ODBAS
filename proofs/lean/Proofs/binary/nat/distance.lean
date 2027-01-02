import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Order.Ring.Rat
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Odbas.Distances
import Odbas.NearMisses
import Odbas.Symmetries

/-! (ℕ, dist) -/

namespace binary.nat.distance
open Odbas

private theorem one : 0 < ((1 : Nat) : ℚ) := by norm_num
private theorem two : ((2 : Nat) : ℚ) = 2 * (1 : Nat) := by norm_num
private theorem far : Distances.Distance (fun a b => ((a : Int) - b).natAbs : Nat → Nat → Nat)
    ((↑) : Nat → ℚ) 0 where
  injective h := Nat.cast_injective h
  same a b := by rw [Nat.cast_natAbs]; push_cast; rfl
  positive a := Nat.cast_nonneg a
  zero := Nat.cast_zero

theorem well_defined : Binary.WellDefined (fun a b => ((a : Int) - b).natAbs : Nat → Nat → Nat) :=
  far.wellDefined

theorem closed : Binary.Closed (fun a b => ((a : Int) - b).natAbs : Nat → Nat → Nat) := far.closed

theorem unital : Binary.Unital (fun a b => ((a : Int) - b).natAbs : Nat → Nat → Nat) := far.unital

theorem left_unital : Binary.LeftUnital (fun a b => ((a : Int) - b).natAbs : Nat → Nat → Nat) :=
  far.leftUnital

theorem right_unital : Binary.RightUnital (fun a b => ((a : Int) - b).natAbs : Nat → Nat → Nat) :=
  far.rightUnital

theorem inversible : Binary.Inversible (fun a b => ((a : Int) - b).natAbs : Nat → Nat → Nat) :=
  far.inversible

theorem left_inversible :
    Binary.LeftInversible (fun a b => ((a : Int) - b).natAbs : Nat → Nat → Nat) :=
  far.leftInversible

theorem right_inversible :
    Binary.RightInversible (fun a b => ((a : Int) - b).natAbs : Nat → Nat → Nat) :=
  far.rightInversible

theorem weakly_inversible :
    Binary.WeaklyInversible (fun a b => ((a : Int) - b).natAbs : Nat → Nat → Nat) :=
  far.weaklyInversible

theorem regular : Binary.Regular (fun a b => ((a : Int) - b).natAbs : Nat → Nat → Nat) :=
  far.regular

theorem uniquely_regular :
    Binary.UniquelyRegular (fun a b => ((a : Int) - b).natAbs : Nat → Nat → Nat) :=
  far.uniquelyRegular

theorem left_cancellative :
    ¬ Binary.LeftCancellative (fun a b => ((a : Int) - b).natAbs : Nat → Nat → Nat) :=
  far.not_leftCancellative one two

theorem right_cancellative :
    ¬ Binary.RightCancellative (fun a b => ((a : Int) - b).natAbs : Nat → Nat → Nat) :=
  far.not_rightCancellative one two

theorem associative : ¬ Binary.Associative (fun a b => ((a : Int) - b).natAbs : Nat → Nat → Nat) :=
  far.not_associative one two

theorem flexible : Binary.Flexible (fun a b => ((a : Int) - b).natAbs : Nat → Nat → Nat) :=
  far.flexible

theorem commutative : Binary.Commutative (fun a b => ((a : Int) - b).natAbs : Nat → Nat → Nat) :=
  far.commutative

theorem centerless : ¬ Binary.Centerless (fun a b => ((a : Int) - b).natAbs : Nat → Nat → Nat) :=
  far.not_centerless one

theorem anticommutative :
    Binary.Anticommutative (fun a b => ((a : Int) - b).natAbs : Nat → Nat → Nat) :=
  far.anticommutative

theorem left_anticommutative :
    Binary.LeftAnticommutative (fun a b => ((a : Int) - b).natAbs : Nat → Nat → Nat) :=
  far.leftAnticommutative

theorem right_anticommutative :
    Binary.RightAnticommutative (fun a b => ((a : Int) - b).natAbs : Nat → Nat → Nat) :=
  far.rightAnticommutative

theorem absorbant : ¬ Binary.Absorbant (fun a b => ((a : Int) - b).natAbs : Nat → Nat → Nat) :=
  far.not_absorbant one

theorem left_absorbant :
    ¬ Binary.LeftAbsorbant (fun a b => ((a : Int) - b).natAbs : Nat → Nat → Nat) :=
  far.not_leftAbsorbant one

theorem right_absorbant :
    ¬ Binary.RightAbsorbant (fun a b => ((a : Int) - b).natAbs : Nat → Nat → Nat) :=
  far.not_rightAbsorbant one

theorem idempotent : ¬ Binary.Idempotent (fun a b => ((a : Int) - b).natAbs : Nat → Nat → Nat) :=
  far.not_idempotent one

theorem conservative :
    ¬ Binary.Conservative (fun a b => ((a : Int) - b).natAbs : Nat → Nat → Nat) :=
  far.not_conservative one

theorem unipotent : Binary.Unipotent (fun a b => ((a : Int) - b).natAbs : Nat → Nat → Nat) :=
  far.unipotent

theorem periodic : Binary.Periodic (fun a b => ((a : Int) - b).natAbs : Nat → Nat → Nat) :=
  far.periodic

theorem left_zeropotent :
    ¬ Binary.LeftZeropotent (fun a b => ((a : Int) - b).natAbs : Nat → Nat → Nat) :=
  far.not_leftZeropotent one

theorem right_zeropotent :
    ¬ Binary.RightZeropotent (fun a b => ((a : Int) - b).natAbs : Nat → Nat → Nat) :=
  far.not_rightZeropotent one

theorem left_unar : ¬ Binary.LeftUnar (fun a b => ((a : Int) - b).natAbs : Nat → Nat → Nat) :=
  far.not_leftUnar one

theorem right_unar : ¬ Binary.RightUnar (fun a b => ((a : Int) - b).natAbs : Nat → Nat → Nat) :=
  far.not_rightUnar one

theorem left_zero : ¬ Binary.LeftZero (fun a b => ((a : Int) - b).natAbs : Nat → Nat → Nat) :=
  far.not_leftZero one

theorem right_zero : ¬ Binary.RightZero (fun a b => ((a : Int) - b).natAbs : Nat → Nat → Nat) :=
  far.not_rightZero one

theorem left_autodistributive :
    ¬ Binary.LeftAutodistributive (fun a b => ((a : Int) - b).natAbs : Nat → Nat → Nat) :=
  far.not_leftAutodistributive one

theorem right_autodistributive :
    ¬ Binary.RightAutodistributive (fun a b => ((a : Int) - b).natAbs : Nat → Nat → Nat) :=
  far.not_rightAutodistributive one

theorem moufang : ¬ Binary.Moufang (fun a b => ((a : Int) - b).natAbs : Nat → Nat → Nat) :=
  far.not_moufang one two

theorem left_alternative :
    ¬ Binary.LeftAlternative (fun a b => ((a : Int) - b).natAbs : Nat → Nat → Nat) :=
  far.not_leftAlternative one two

theorem right_alternative :
    ¬ Binary.RightAlternative (fun a b => ((a : Int) - b).natAbs : Nat → Nat → Nat) :=
  far.not_rightAlternative one two

theorem power_associative :
    Binary.PowerAssociative (fun a b => ((a : Int) - b).natAbs : Nat → Nat → Nat) :=
  far.powerAssociative

theorem left_semimedial :
    ¬ Binary.LeftSemimedial (fun a b => ((a : Int) - b).natAbs : Nat → Nat → Nat) :=
  far.not_leftSemimedial one two

theorem right_semimedial :
    ¬ Binary.RightSemimedial (fun a b => ((a : Int) - b).natAbs : Nat → Nat → Nat) :=
  far.not_rightSemimedial one two

theorem medial : ¬ Binary.Medial (fun a b => ((a : Int) - b).natAbs : Nat → Nat → Nat) :=
  far.not_medial one two

theorem jordan_identity :
    Binary.JordanIdentity (fun a b => ((a : Int) - b).natAbs : Nat → Nat → Nat) :=
  far.jordanIdentity

theorem central : ¬ Binary.Central (fun a b => ((a : Int) - b).natAbs : Nat → Nat → Nat) :=
  far.not_central one

theorem left_divisible :
    ¬ Binary.LeftDivisible (fun a b => ((a : Int) - b).natAbs : Nat → Nat → Nat) :=
  far.not_leftDivisible one two

theorem left_divisible_not_unique :
    Binary.NotUnique.LeftDivisible (fun a b => ((a : Int) - b).natAbs : Nat → Nat → Nat) :=
  far.reaches fun a b => ⟨a + b, Nat.cast_add a b⟩

theorem right_divisible :
    ¬ Binary.RightDivisible (fun a b => ((a : Int) - b).natAbs : Nat → Nat → Nat) :=
  far.not_rightDivisible one two

theorem right_divisible_not_unique :
    Binary.NotUnique.RightDivisible (fun a b => ((a : Int) - b).natAbs : Nat → Nat → Nat) :=
  far.reaches' fun a b => ⟨a + b, Nat.cast_add a b⟩

theorem rigid : Binary.Rigid (fun a b => ((a : Int) - b).natAbs : Nat → Nat → Nat) :=
  Symmetries.nat_distance fun _ _ => rfl

end binary.nat.distance
