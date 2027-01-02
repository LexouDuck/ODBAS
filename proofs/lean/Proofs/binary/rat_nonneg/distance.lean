import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Order.Ring.Rat
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Odbas.Distances
import Odbas.NearMisses
import Odbas.Symmetries

/-! (ℚ⁺, dist) -/

namespace binary.rat_nonneg.distance
open Odbas

private theorem one : 0 < (⟨1, by norm_num⟩ : {x : ℚ // 0 ≤ x}).1 := by norm_num
private theorem two : (⟨2, by norm_num⟩ : {x : ℚ // 0 ≤ x}).1 = 2 * (⟨1, by norm_num⟩ : {x : ℚ // 0 ≤ x}).1 := by norm_num
private theorem far : Distances.Distance (fun a b => ⟨|a.1 - b.1|, abs_nonneg _⟩ : {x : ℚ // 0 ≤ x} → {x : ℚ // 0 ≤ x} → {x : ℚ // 0 ≤ x})
    Subtype.val ⟨0, le_rfl⟩ :=
  ⟨Subtype.ext, fun _ _ => rfl, fun a => a.2, rfl⟩

theorem well_defined :
    Binary.WellDefined (fun a b => ⟨|a.1 - b.1|, abs_nonneg _⟩ : {x : ℚ // 0 ≤ x} → {x : ℚ // 0 ≤ x} → {x : ℚ // 0 ≤ x}) :=
  far.wellDefined

theorem closed :
    Binary.Closed (fun a b => ⟨|a.1 - b.1|, abs_nonneg _⟩ : {x : ℚ // 0 ≤ x} → {x : ℚ // 0 ≤ x} → {x : ℚ // 0 ≤ x}) :=
  far.closed

theorem unital :
    Binary.Unital (fun a b => ⟨|a.1 - b.1|, abs_nonneg _⟩ : {x : ℚ // 0 ≤ x} → {x : ℚ // 0 ≤ x} → {x : ℚ // 0 ≤ x}) :=
  far.unital

theorem left_unital :
    Binary.LeftUnital (fun a b => ⟨|a.1 - b.1|, abs_nonneg _⟩ : {x : ℚ // 0 ≤ x} → {x : ℚ // 0 ≤ x} → {x : ℚ // 0 ≤ x}) :=
  far.leftUnital

theorem right_unital :
    Binary.RightUnital (fun a b => ⟨|a.1 - b.1|, abs_nonneg _⟩ : {x : ℚ // 0 ≤ x} → {x : ℚ // 0 ≤ x} → {x : ℚ // 0 ≤ x}) :=
  far.rightUnital

theorem inversible :
    Binary.Inversible (fun a b => ⟨|a.1 - b.1|, abs_nonneg _⟩ : {x : ℚ // 0 ≤ x} → {x : ℚ // 0 ≤ x} → {x : ℚ // 0 ≤ x}) :=
  far.inversible

theorem left_inversible :
    Binary.LeftInversible (fun a b => ⟨|a.1 - b.1|, abs_nonneg _⟩ : {x : ℚ // 0 ≤ x} → {x : ℚ // 0 ≤ x} → {x : ℚ // 0 ≤ x}) :=
  far.leftInversible

theorem right_inversible :
    Binary.RightInversible (fun a b => ⟨|a.1 - b.1|, abs_nonneg _⟩ : {x : ℚ // 0 ≤ x} → {x : ℚ // 0 ≤ x} → {x : ℚ // 0 ≤ x}) :=
  far.rightInversible

theorem weakly_inversible :
    Binary.WeaklyInversible (fun a b => ⟨|a.1 - b.1|, abs_nonneg _⟩ : {x : ℚ // 0 ≤ x} → {x : ℚ // 0 ≤ x} → {x : ℚ // 0 ≤ x}) :=
  far.weaklyInversible

theorem regular :
    Binary.Regular (fun a b => ⟨|a.1 - b.1|, abs_nonneg _⟩ : {x : ℚ // 0 ≤ x} → {x : ℚ // 0 ≤ x} → {x : ℚ // 0 ≤ x}) :=
  far.regular

theorem uniquely_regular :
    Binary.UniquelyRegular (fun a b => ⟨|a.1 - b.1|, abs_nonneg _⟩ : {x : ℚ // 0 ≤ x} → {x : ℚ // 0 ≤ x} → {x : ℚ // 0 ≤ x}) :=
  far.uniquelyRegular

theorem left_cancellative :
    ¬ Binary.LeftCancellative (fun a b => ⟨|a.1 - b.1|, abs_nonneg _⟩ : {x : ℚ // 0 ≤ x} → {x : ℚ // 0 ≤ x} → {x : ℚ // 0 ≤ x}) :=
  far.not_leftCancellative one two

theorem right_cancellative :
    ¬ Binary.RightCancellative (fun a b => ⟨|a.1 - b.1|, abs_nonneg _⟩ : {x : ℚ // 0 ≤ x} → {x : ℚ // 0 ≤ x} → {x : ℚ // 0 ≤ x}) :=
  far.not_rightCancellative one two

theorem associative :
    ¬ Binary.Associative (fun a b => ⟨|a.1 - b.1|, abs_nonneg _⟩ : {x : ℚ // 0 ≤ x} → {x : ℚ // 0 ≤ x} → {x : ℚ // 0 ≤ x}) :=
  far.not_associative one two

theorem flexible :
    Binary.Flexible (fun a b => ⟨|a.1 - b.1|, abs_nonneg _⟩ : {x : ℚ // 0 ≤ x} → {x : ℚ // 0 ≤ x} → {x : ℚ // 0 ≤ x}) :=
  far.flexible

theorem commutative :
    Binary.Commutative (fun a b => ⟨|a.1 - b.1|, abs_nonneg _⟩ : {x : ℚ // 0 ≤ x} → {x : ℚ // 0 ≤ x} → {x : ℚ // 0 ≤ x}) :=
  far.commutative

theorem centerless :
    ¬ Binary.Centerless (fun a b => ⟨|a.1 - b.1|, abs_nonneg _⟩ : {x : ℚ // 0 ≤ x} → {x : ℚ // 0 ≤ x} → {x : ℚ // 0 ≤ x}) :=
  far.not_centerless one

theorem anticommutative :
    Binary.Anticommutative (fun a b => ⟨|a.1 - b.1|, abs_nonneg _⟩ : {x : ℚ // 0 ≤ x} → {x : ℚ // 0 ≤ x} → {x : ℚ // 0 ≤ x}) :=
  far.anticommutative

theorem left_anticommutative :
    Binary.LeftAnticommutative (fun a b => ⟨|a.1 - b.1|, abs_nonneg _⟩ : {x : ℚ // 0 ≤ x} → {x : ℚ // 0 ≤ x} → {x : ℚ // 0 ≤ x}) :=
  far.leftAnticommutative

theorem right_anticommutative :
    Binary.RightAnticommutative (fun a b => ⟨|a.1 - b.1|, abs_nonneg _⟩ : {x : ℚ // 0 ≤ x} → {x : ℚ // 0 ≤ x} → {x : ℚ // 0 ≤ x}) :=
  far.rightAnticommutative

theorem absorbant :
    ¬ Binary.Absorbant (fun a b => ⟨|a.1 - b.1|, abs_nonneg _⟩ : {x : ℚ // 0 ≤ x} → {x : ℚ // 0 ≤ x} → {x : ℚ // 0 ≤ x}) :=
  far.not_absorbant one

theorem left_absorbant :
    ¬ Binary.LeftAbsorbant (fun a b => ⟨|a.1 - b.1|, abs_nonneg _⟩ : {x : ℚ // 0 ≤ x} → {x : ℚ // 0 ≤ x} → {x : ℚ // 0 ≤ x}) :=
  far.not_leftAbsorbant one

theorem right_absorbant :
    ¬ Binary.RightAbsorbant (fun a b => ⟨|a.1 - b.1|, abs_nonneg _⟩ : {x : ℚ // 0 ≤ x} → {x : ℚ // 0 ≤ x} → {x : ℚ // 0 ≤ x}) :=
  far.not_rightAbsorbant one

theorem idempotent :
    ¬ Binary.Idempotent (fun a b => ⟨|a.1 - b.1|, abs_nonneg _⟩ : {x : ℚ // 0 ≤ x} → {x : ℚ // 0 ≤ x} → {x : ℚ // 0 ≤ x}) :=
  far.not_idempotent one

theorem conservative :
    ¬ Binary.Conservative (fun a b => ⟨|a.1 - b.1|, abs_nonneg _⟩ : {x : ℚ // 0 ≤ x} → {x : ℚ // 0 ≤ x} → {x : ℚ // 0 ≤ x}) :=
  far.not_conservative one

theorem unipotent :
    Binary.Unipotent (fun a b => ⟨|a.1 - b.1|, abs_nonneg _⟩ : {x : ℚ // 0 ≤ x} → {x : ℚ // 0 ≤ x} → {x : ℚ // 0 ≤ x}) :=
  far.unipotent

theorem periodic :
    Binary.Periodic (fun a b => ⟨|a.1 - b.1|, abs_nonneg _⟩ : {x : ℚ // 0 ≤ x} → {x : ℚ // 0 ≤ x} → {x : ℚ // 0 ≤ x}) :=
  far.periodic

theorem left_zeropotent :
    ¬ Binary.LeftZeropotent (fun a b => ⟨|a.1 - b.1|, abs_nonneg _⟩ : {x : ℚ // 0 ≤ x} → {x : ℚ // 0 ≤ x} → {x : ℚ // 0 ≤ x}) :=
  far.not_leftZeropotent one

theorem right_zeropotent :
    ¬ Binary.RightZeropotent (fun a b => ⟨|a.1 - b.1|, abs_nonneg _⟩ : {x : ℚ // 0 ≤ x} → {x : ℚ // 0 ≤ x} → {x : ℚ // 0 ≤ x}) :=
  far.not_rightZeropotent one

theorem left_unar :
    ¬ Binary.LeftUnar (fun a b => ⟨|a.1 - b.1|, abs_nonneg _⟩ : {x : ℚ // 0 ≤ x} → {x : ℚ // 0 ≤ x} → {x : ℚ // 0 ≤ x}) :=
  far.not_leftUnar one

theorem right_unar :
    ¬ Binary.RightUnar (fun a b => ⟨|a.1 - b.1|, abs_nonneg _⟩ : {x : ℚ // 0 ≤ x} → {x : ℚ // 0 ≤ x} → {x : ℚ // 0 ≤ x}) :=
  far.not_rightUnar one

theorem left_zero :
    ¬ Binary.LeftZero (fun a b => ⟨|a.1 - b.1|, abs_nonneg _⟩ : {x : ℚ // 0 ≤ x} → {x : ℚ // 0 ≤ x} → {x : ℚ // 0 ≤ x}) :=
  far.not_leftZero one

theorem right_zero :
    ¬ Binary.RightZero (fun a b => ⟨|a.1 - b.1|, abs_nonneg _⟩ : {x : ℚ // 0 ≤ x} → {x : ℚ // 0 ≤ x} → {x : ℚ // 0 ≤ x}) :=
  far.not_rightZero one

theorem left_autodistributive :
    ¬ Binary.LeftAutodistributive (fun a b => ⟨|a.1 - b.1|, abs_nonneg _⟩ : {x : ℚ // 0 ≤ x} → {x : ℚ // 0 ≤ x} → {x : ℚ // 0 ≤ x}) :=
  far.not_leftAutodistributive one

theorem right_autodistributive :
    ¬ Binary.RightAutodistributive (fun a b => ⟨|a.1 - b.1|, abs_nonneg _⟩ : {x : ℚ // 0 ≤ x} → {x : ℚ // 0 ≤ x} → {x : ℚ // 0 ≤ x}) :=
  far.not_rightAutodistributive one

theorem moufang :
    ¬ Binary.Moufang (fun a b => ⟨|a.1 - b.1|, abs_nonneg _⟩ : {x : ℚ // 0 ≤ x} → {x : ℚ // 0 ≤ x} → {x : ℚ // 0 ≤ x}) :=
  far.not_moufang one two

theorem left_alternative :
    ¬ Binary.LeftAlternative (fun a b => ⟨|a.1 - b.1|, abs_nonneg _⟩ : {x : ℚ // 0 ≤ x} → {x : ℚ // 0 ≤ x} → {x : ℚ // 0 ≤ x}) :=
  far.not_leftAlternative one two

theorem right_alternative :
    ¬ Binary.RightAlternative (fun a b => ⟨|a.1 - b.1|, abs_nonneg _⟩ : {x : ℚ // 0 ≤ x} → {x : ℚ // 0 ≤ x} → {x : ℚ // 0 ≤ x}) :=
  far.not_rightAlternative one two

theorem power_associative :
    Binary.PowerAssociative (fun a b => ⟨|a.1 - b.1|, abs_nonneg _⟩ : {x : ℚ // 0 ≤ x} → {x : ℚ // 0 ≤ x} → {x : ℚ // 0 ≤ x}) :=
  far.powerAssociative

theorem left_semimedial :
    ¬ Binary.LeftSemimedial (fun a b => ⟨|a.1 - b.1|, abs_nonneg _⟩ : {x : ℚ // 0 ≤ x} → {x : ℚ // 0 ≤ x} → {x : ℚ // 0 ≤ x}) :=
  far.not_leftSemimedial one two

theorem right_semimedial :
    ¬ Binary.RightSemimedial (fun a b => ⟨|a.1 - b.1|, abs_nonneg _⟩ : {x : ℚ // 0 ≤ x} → {x : ℚ // 0 ≤ x} → {x : ℚ // 0 ≤ x}) :=
  far.not_rightSemimedial one two

theorem medial :
    ¬ Binary.Medial (fun a b => ⟨|a.1 - b.1|, abs_nonneg _⟩ : {x : ℚ // 0 ≤ x} → {x : ℚ // 0 ≤ x} → {x : ℚ // 0 ≤ x}) :=
  far.not_medial one two

theorem jordan_identity :
    Binary.JordanIdentity (fun a b => ⟨|a.1 - b.1|, abs_nonneg _⟩ : {x : ℚ // 0 ≤ x} → {x : ℚ // 0 ≤ x} → {x : ℚ // 0 ≤ x}) :=
  far.jordanIdentity

theorem central :
    ¬ Binary.Central (fun a b => ⟨|a.1 - b.1|, abs_nonneg _⟩ : {x : ℚ // 0 ≤ x} → {x : ℚ // 0 ≤ x} → {x : ℚ // 0 ≤ x}) :=
  far.not_central one

theorem left_divisible :
    ¬ Binary.LeftDivisible (fun a b => ⟨|a.1 - b.1|, abs_nonneg _⟩ : {x : ℚ // 0 ≤ x} → {x : ℚ // 0 ≤ x} → {x : ℚ // 0 ≤ x}) :=
  far.not_leftDivisible one two

theorem left_divisible_not_unique :
    Binary.NotUnique.LeftDivisible (fun a b => ⟨|a.1 - b.1|, abs_nonneg _⟩ : {x : ℚ // 0 ≤ x} → {x : ℚ // 0 ≤ x} → {x : ℚ // 0 ≤ x}) :=
  far.reaches fun a b => ⟨⟨a.1 + b.1, add_nonneg a.2 b.2⟩, rfl⟩

theorem right_divisible :
    ¬ Binary.RightDivisible (fun a b => ⟨|a.1 - b.1|, abs_nonneg _⟩ : {x : ℚ // 0 ≤ x} → {x : ℚ // 0 ≤ x} → {x : ℚ // 0 ≤ x}) :=
  far.not_rightDivisible one two

theorem right_divisible_not_unique :
    Binary.NotUnique.RightDivisible (fun a b => ⟨|a.1 - b.1|, abs_nonneg _⟩ : {x : ℚ // 0 ≤ x} → {x : ℚ // 0 ≤ x} → {x : ℚ // 0 ≤ x}) :=
  far.reaches' fun a b => ⟨⟨a.1 + b.1, add_nonneg a.2 b.2⟩, rfl⟩

theorem rigid :
    ¬ Binary.Rigid (fun a b => ⟨|a.1 - b.1|, abs_nonneg _⟩ : {x : ℚ // 0 ≤ x} → {x : ℚ // 0 ≤ x} → {x : ℚ // 0 ≤ x}) :=
  Symmetries.not_rigid_pair (fun x => ⟨2 * x.1, mul_nonneg zero_le_two x.2⟩) (fun x => ⟨x.1 / 2, div_nonneg x.2 zero_le_two⟩)
  (fun a => Subtype.ext (mul_div_cancel_left₀ a.1 two_ne_zero)) (fun a => Subtype.ext (mul_div_cancel₀ a.1 two_ne_zero))
  (fun a b => Subtype.ext (by show 2 * |a.1 - b.1| = |2 * a.1 - 2 * b.1|; rw [← mul_sub, abs_mul, abs_two])) (a := ⟨1, zero_le_one⟩) fun h => by have h := congrArg Subtype.val h; norm_num at h

end binary.rat_nonneg.distance
