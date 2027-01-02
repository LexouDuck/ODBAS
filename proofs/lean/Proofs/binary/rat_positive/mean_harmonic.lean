import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.Ring.Rat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Odbas.Averages
import Odbas.Symmetries

/-! (ℚ⁺*, mean_H) -/

namespace binary.rat_positive.mean_harmonic
open Odbas

private def one : {x : ℚ // 0 < x} := ⟨1, by norm_num⟩
private def two : {x : ℚ // 0 < x} := ⟨2, by norm_num⟩
/-- It is the arithmetic mean of the reciprocals. -/
private theorem harmonic : Averages.Mean (fun a b => ⟨2 * a.1 * b.1 / (a.1 + b.1), div_pos (mul_pos (mul_pos zero_lt_two a.2) b.2) (add_pos a.2 b.2)⟩ : {x : ℚ // 0 < x} → {x : ℚ // 0 < x} → {x : ℚ // 0 < x})
    (fun a => a.1⁻¹) one two where
  injective h := Subtype.ext (inv_injective h)
  same a b := by
    have := a.2.ne'
    have := b.2.ne'
    have := (add_pos a.2 b.2).ne'
    field_simp
    try ring
  two h := by have := congrArg Subtype.val h; norm_num [one, two] at this

theorem well_defined :
    Binary.WellDefined (fun a b => ⟨2 * a.1 * b.1 / (a.1 + b.1), div_pos (mul_pos (mul_pos zero_lt_two a.2) b.2) (add_pos a.2 b.2)⟩ : {x : ℚ // 0 < x} → {x : ℚ // 0 < x} → {x : ℚ // 0 < x}) :=
  Averages.wellDefined

theorem closed :
    Binary.Closed (fun a b => ⟨2 * a.1 * b.1 / (a.1 + b.1), div_pos (mul_pos (mul_pos zero_lt_two a.2) b.2) (add_pos a.2 b.2)⟩ : {x : ℚ // 0 < x} → {x : ℚ // 0 < x} → {x : ℚ // 0 < x}) :=
  Averages.closed

theorem unital :
    ¬ Binary.Unital (fun a b => ⟨2 * a.1 * b.1 / (a.1 + b.1), div_pos (mul_pos (mul_pos zero_lt_two a.2) b.2) (add_pos a.2 b.2)⟩ : {x : ℚ // 0 < x} → {x : ℚ // 0 < x} → {x : ℚ // 0 < x}) :=
  harmonic.not_unital

theorem left_unital :
    ¬ Binary.LeftUnital (fun a b => ⟨2 * a.1 * b.1 / (a.1 + b.1), div_pos (mul_pos (mul_pos zero_lt_two a.2) b.2) (add_pos a.2 b.2)⟩ : {x : ℚ // 0 < x} → {x : ℚ // 0 < x} → {x : ℚ // 0 < x}) :=
  harmonic.not_leftUnital

theorem right_unital :
    ¬ Binary.RightUnital (fun a b => ⟨2 * a.1 * b.1 / (a.1 + b.1), div_pos (mul_pos (mul_pos zero_lt_two a.2) b.2) (add_pos a.2 b.2)⟩ : {x : ℚ // 0 < x} → {x : ℚ // 0 < x} → {x : ℚ // 0 < x}) :=
  harmonic.not_rightUnital

theorem inversible :
    ¬ Binary.Inversible (fun a b => ⟨2 * a.1 * b.1 / (a.1 + b.1), div_pos (mul_pos (mul_pos zero_lt_two a.2) b.2) (add_pos a.2 b.2)⟩ : {x : ℚ // 0 < x} → {x : ℚ // 0 < x} → {x : ℚ // 0 < x}) :=
  harmonic.not_inversible

theorem left_inversible :
    ¬ Binary.LeftInversible (fun a b => ⟨2 * a.1 * b.1 / (a.1 + b.1), div_pos (mul_pos (mul_pos zero_lt_two a.2) b.2) (add_pos a.2 b.2)⟩ : {x : ℚ // 0 < x} → {x : ℚ // 0 < x} → {x : ℚ // 0 < x}) :=
  harmonic.not_leftInversible

theorem right_inversible :
    ¬ Binary.RightInversible (fun a b => ⟨2 * a.1 * b.1 / (a.1 + b.1), div_pos (mul_pos (mul_pos zero_lt_two a.2) b.2) (add_pos a.2 b.2)⟩ : {x : ℚ // 0 < x} → {x : ℚ // 0 < x} → {x : ℚ // 0 < x}) :=
  harmonic.not_rightInversible

theorem weakly_inversible :
    ¬ Binary.WeaklyInversible (fun a b => ⟨2 * a.1 * b.1 / (a.1 + b.1), div_pos (mul_pos (mul_pos zero_lt_two a.2) b.2) (add_pos a.2 b.2)⟩ : {x : ℚ // 0 < x} → {x : ℚ // 0 < x} → {x : ℚ // 0 < x}) :=
  harmonic.not_weaklyInversible

theorem regular :
    Binary.Regular (fun a b => ⟨2 * a.1 * b.1 / (a.1 + b.1), div_pos (mul_pos (mul_pos zero_lt_two a.2) b.2) (add_pos a.2 b.2)⟩ : {x : ℚ // 0 < x} → {x : ℚ // 0 < x} → {x : ℚ // 0 < x}) :=
  Averages.regular harmonic.average

theorem uniquely_regular :
    Binary.UniquelyRegular (fun a b => ⟨2 * a.1 * b.1 / (a.1 + b.1), div_pos (mul_pos (mul_pos zero_lt_two a.2) b.2) (add_pos a.2 b.2)⟩ : {x : ℚ // 0 < x} → {x : ℚ // 0 < x} → {x : ℚ // 0 < x}) :=
  harmonic.uniquelyRegular

theorem left_cancellative :
    Binary.LeftCancellative (fun a b => ⟨2 * a.1 * b.1 / (a.1 + b.1), div_pos (mul_pos (mul_pos zero_lt_two a.2) b.2) (add_pos a.2 b.2)⟩ : {x : ℚ // 0 < x} → {x : ℚ // 0 < x} → {x : ℚ // 0 < x}) :=
  harmonic.leftCancellative

theorem right_cancellative :
    Binary.RightCancellative (fun a b => ⟨2 * a.1 * b.1 / (a.1 + b.1), div_pos (mul_pos (mul_pos zero_lt_two a.2) b.2) (add_pos a.2 b.2)⟩ : {x : ℚ // 0 < x} → {x : ℚ // 0 < x} → {x : ℚ // 0 < x}) :=
  harmonic.rightCancellative

theorem associative :
    ¬ Binary.Associative (fun a b => ⟨2 * a.1 * b.1 / (a.1 + b.1), div_pos (mul_pos (mul_pos zero_lt_two a.2) b.2) (add_pos a.2 b.2)⟩ : {x : ℚ // 0 < x} → {x : ℚ // 0 < x} → {x : ℚ // 0 < x}) :=
  harmonic.not_associative

theorem flexible :
    Binary.Flexible (fun a b => ⟨2 * a.1 * b.1 / (a.1 + b.1), div_pos (mul_pos (mul_pos zero_lt_two a.2) b.2) (add_pos a.2 b.2)⟩ : {x : ℚ // 0 < x} → {x : ℚ // 0 < x} → {x : ℚ // 0 < x}) :=
  Averages.flexible harmonic.average

theorem commutative :
    Binary.Commutative (fun a b => ⟨2 * a.1 * b.1 / (a.1 + b.1), div_pos (mul_pos (mul_pos zero_lt_two a.2) b.2) (add_pos a.2 b.2)⟩ : {x : ℚ // 0 < x} → {x : ℚ // 0 < x} → {x : ℚ // 0 < x}) :=
  Averages.commutative harmonic.average

theorem centerless :
    ¬ Binary.Centerless (fun a b => ⟨2 * a.1 * b.1 / (a.1 + b.1), div_pos (mul_pos (mul_pos zero_lt_two a.2) b.2) (add_pos a.2 b.2)⟩ : {x : ℚ // 0 < x} → {x : ℚ // 0 < x} → {x : ℚ // 0 < x}) :=
  harmonic.not_centerless

theorem anticommutative :
    ¬ Binary.Anticommutative (fun a b => ⟨2 * a.1 * b.1 / (a.1 + b.1), div_pos (mul_pos (mul_pos zero_lt_two a.2) b.2) (add_pos a.2 b.2)⟩ : {x : ℚ // 0 < x} → {x : ℚ // 0 < x} → {x : ℚ // 0 < x}) :=
  harmonic.not_anticommutative

theorem left_anticommutative :
    ¬ Binary.LeftAnticommutative (fun a b => ⟨2 * a.1 * b.1 / (a.1 + b.1), div_pos (mul_pos (mul_pos zero_lt_two a.2) b.2) (add_pos a.2 b.2)⟩ : {x : ℚ // 0 < x} → {x : ℚ // 0 < x} → {x : ℚ // 0 < x}) :=
  harmonic.not_leftAnticommutative

theorem right_anticommutative :
    ¬ Binary.RightAnticommutative (fun a b => ⟨2 * a.1 * b.1 / (a.1 + b.1), div_pos (mul_pos (mul_pos zero_lt_two a.2) b.2) (add_pos a.2 b.2)⟩ : {x : ℚ // 0 < x} → {x : ℚ // 0 < x} → {x : ℚ // 0 < x}) :=
  harmonic.not_rightAnticommutative

theorem absorbant :
    ¬ Binary.Absorbant (fun a b => ⟨2 * a.1 * b.1 / (a.1 + b.1), div_pos (mul_pos (mul_pos zero_lt_two a.2) b.2) (add_pos a.2 b.2)⟩ : {x : ℚ // 0 < x} → {x : ℚ // 0 < x} → {x : ℚ // 0 < x}) :=
  harmonic.not_absorbant

theorem left_absorbant :
    ¬ Binary.LeftAbsorbant (fun a b => ⟨2 * a.1 * b.1 / (a.1 + b.1), div_pos (mul_pos (mul_pos zero_lt_two a.2) b.2) (add_pos a.2 b.2)⟩ : {x : ℚ // 0 < x} → {x : ℚ // 0 < x} → {x : ℚ // 0 < x}) :=
  harmonic.not_leftAbsorbant

theorem right_absorbant :
    ¬ Binary.RightAbsorbant (fun a b => ⟨2 * a.1 * b.1 / (a.1 + b.1), div_pos (mul_pos (mul_pos zero_lt_two a.2) b.2) (add_pos a.2 b.2)⟩ : {x : ℚ // 0 < x} → {x : ℚ // 0 < x} → {x : ℚ // 0 < x}) :=
  harmonic.not_rightAbsorbant

theorem idempotent :
    Binary.Idempotent (fun a b => ⟨2 * a.1 * b.1 / (a.1 + b.1), div_pos (mul_pos (mul_pos zero_lt_two a.2) b.2) (add_pos a.2 b.2)⟩ : {x : ℚ // 0 < x} → {x : ℚ // 0 < x} → {x : ℚ // 0 < x}) :=
  Averages.idempotent harmonic.average

theorem conservative :
    ¬ Binary.Conservative (fun a b => ⟨2 * a.1 * b.1 / (a.1 + b.1), div_pos (mul_pos (mul_pos zero_lt_two a.2) b.2) (add_pos a.2 b.2)⟩ : {x : ℚ // 0 < x} → {x : ℚ // 0 < x} → {x : ℚ // 0 < x}) :=
  harmonic.not_conservative

theorem unipotent :
    ¬ Binary.Unipotent (fun a b => ⟨2 * a.1 * b.1 / (a.1 + b.1), div_pos (mul_pos (mul_pos zero_lt_two a.2) b.2) (add_pos a.2 b.2)⟩ : {x : ℚ // 0 < x} → {x : ℚ // 0 < x} → {x : ℚ // 0 < x}) :=
  harmonic.not_unipotent

theorem periodic :
    ¬ Binary.Periodic (fun a b => ⟨2 * a.1 * b.1 / (a.1 + b.1), div_pos (mul_pos (mul_pos zero_lt_two a.2) b.2) (add_pos a.2 b.2)⟩ : {x : ℚ // 0 < x} → {x : ℚ // 0 < x} → {x : ℚ // 0 < x}) :=
  harmonic.not_periodic

theorem left_zeropotent :
    ¬ Binary.LeftZeropotent (fun a b => ⟨2 * a.1 * b.1 / (a.1 + b.1), div_pos (mul_pos (mul_pos zero_lt_two a.2) b.2) (add_pos a.2 b.2)⟩ : {x : ℚ // 0 < x} → {x : ℚ // 0 < x} → {x : ℚ // 0 < x}) :=
  harmonic.not_leftZeropotent

theorem right_zeropotent :
    ¬ Binary.RightZeropotent (fun a b => ⟨2 * a.1 * b.1 / (a.1 + b.1), div_pos (mul_pos (mul_pos zero_lt_two a.2) b.2) (add_pos a.2 b.2)⟩ : {x : ℚ // 0 < x} → {x : ℚ // 0 < x} → {x : ℚ // 0 < x}) :=
  harmonic.not_rightZeropotent

theorem left_unar :
    ¬ Binary.LeftUnar (fun a b => ⟨2 * a.1 * b.1 / (a.1 + b.1), div_pos (mul_pos (mul_pos zero_lt_two a.2) b.2) (add_pos a.2 b.2)⟩ : {x : ℚ // 0 < x} → {x : ℚ // 0 < x} → {x : ℚ // 0 < x}) :=
  harmonic.not_leftUnar

theorem right_unar :
    ¬ Binary.RightUnar (fun a b => ⟨2 * a.1 * b.1 / (a.1 + b.1), div_pos (mul_pos (mul_pos zero_lt_two a.2) b.2) (add_pos a.2 b.2)⟩ : {x : ℚ // 0 < x} → {x : ℚ // 0 < x} → {x : ℚ // 0 < x}) :=
  harmonic.not_rightUnar

theorem left_zero :
    ¬ Binary.LeftZero (fun a b => ⟨2 * a.1 * b.1 / (a.1 + b.1), div_pos (mul_pos (mul_pos zero_lt_two a.2) b.2) (add_pos a.2 b.2)⟩ : {x : ℚ // 0 < x} → {x : ℚ // 0 < x} → {x : ℚ // 0 < x}) :=
  harmonic.not_leftZero

theorem right_zero :
    ¬ Binary.RightZero (fun a b => ⟨2 * a.1 * b.1 / (a.1 + b.1), div_pos (mul_pos (mul_pos zero_lt_two a.2) b.2) (add_pos a.2 b.2)⟩ : {x : ℚ // 0 < x} → {x : ℚ // 0 < x} → {x : ℚ // 0 < x}) :=
  harmonic.not_rightZero

theorem left_autodistributive :
    Binary.LeftAutodistributive (fun a b => ⟨2 * a.1 * b.1 / (a.1 + b.1), div_pos (mul_pos (mul_pos zero_lt_two a.2) b.2) (add_pos a.2 b.2)⟩ : {x : ℚ // 0 < x} → {x : ℚ // 0 < x} → {x : ℚ // 0 < x}) :=
  Averages.leftAutodistributive harmonic.average

theorem right_autodistributive :
    Binary.RightAutodistributive (fun a b => ⟨2 * a.1 * b.1 / (a.1 + b.1), div_pos (mul_pos (mul_pos zero_lt_two a.2) b.2) (add_pos a.2 b.2)⟩ : {x : ℚ // 0 < x} → {x : ℚ // 0 < x} → {x : ℚ // 0 < x}) :=
  Averages.rightAutodistributive harmonic.average

theorem moufang :
    ¬ Binary.Moufang (fun a b => ⟨2 * a.1 * b.1 / (a.1 + b.1), div_pos (mul_pos (mul_pos zero_lt_two a.2) b.2) (add_pos a.2 b.2)⟩ : {x : ℚ // 0 < x} → {x : ℚ // 0 < x} → {x : ℚ // 0 < x}) :=
  harmonic.not_moufang

theorem left_alternative :
    ¬ Binary.LeftAlternative (fun a b => ⟨2 * a.1 * b.1 / (a.1 + b.1), div_pos (mul_pos (mul_pos zero_lt_two a.2) b.2) (add_pos a.2 b.2)⟩ : {x : ℚ // 0 < x} → {x : ℚ // 0 < x} → {x : ℚ // 0 < x}) :=
  harmonic.not_leftAlternative

theorem right_alternative :
    ¬ Binary.RightAlternative (fun a b => ⟨2 * a.1 * b.1 / (a.1 + b.1), div_pos (mul_pos (mul_pos zero_lt_two a.2) b.2) (add_pos a.2 b.2)⟩ : {x : ℚ // 0 < x} → {x : ℚ // 0 < x} → {x : ℚ // 0 < x}) :=
  harmonic.not_rightAlternative

theorem left_semimedial :
    Binary.LeftSemimedial (fun a b => ⟨2 * a.1 * b.1 / (a.1 + b.1), div_pos (mul_pos (mul_pos zero_lt_two a.2) b.2) (add_pos a.2 b.2)⟩ : {x : ℚ // 0 < x} → {x : ℚ // 0 < x} → {x : ℚ // 0 < x}) :=
  Averages.leftSemimedial harmonic.average

theorem right_semimedial :
    Binary.RightSemimedial (fun a b => ⟨2 * a.1 * b.1 / (a.1 + b.1), div_pos (mul_pos (mul_pos zero_lt_two a.2) b.2) (add_pos a.2 b.2)⟩ : {x : ℚ // 0 < x} → {x : ℚ // 0 < x} → {x : ℚ // 0 < x}) :=
  Averages.rightSemimedial harmonic.average

theorem medial :
    Binary.Medial (fun a b => ⟨2 * a.1 * b.1 / (a.1 + b.1), div_pos (mul_pos (mul_pos zero_lt_two a.2) b.2) (add_pos a.2 b.2)⟩ : {x : ℚ // 0 < x} → {x : ℚ // 0 < x} → {x : ℚ // 0 < x}) :=
  Averages.medial harmonic.average

theorem jordan_identity :
    Binary.JordanIdentity (fun a b => ⟨2 * a.1 * b.1 / (a.1 + b.1), div_pos (mul_pos (mul_pos zero_lt_two a.2) b.2) (add_pos a.2 b.2)⟩ : {x : ℚ // 0 < x} → {x : ℚ // 0 < x} → {x : ℚ // 0 < x}) :=
  Averages.jordanIdentity harmonic.average

theorem central :
    ¬ Binary.Central (fun a b => ⟨2 * a.1 * b.1 / (a.1 + b.1), div_pos (mul_pos (mul_pos zero_lt_two a.2) b.2) (add_pos a.2 b.2)⟩ : {x : ℚ // 0 < x} → {x : ℚ // 0 < x} → {x : ℚ // 0 < x}) :=
  harmonic.not_central

theorem left_divisible :
    ¬ Binary.LeftDivisible (fun a b => ⟨2 * a.1 * b.1 / (a.1 + b.1), div_pos (mul_pos (mul_pos zero_lt_two a.2) b.2) (add_pos a.2 b.2)⟩ : {x : ℚ // 0 < x} → {x : ℚ // 0 < x} → {x : ℚ // 0 < x}) :=
  harmonic.not_leftDivisible (a := one) (b := two) fun x h => by
  have := inv_pos.mpr x.2; norm_num [one, two] at h; exact x.2.ne' h

theorem right_divisible :
    ¬ Binary.RightDivisible (fun a b => ⟨2 * a.1 * b.1 / (a.1 + b.1), div_pos (mul_pos (mul_pos zero_lt_two a.2) b.2) (add_pos a.2 b.2)⟩ : {x : ℚ // 0 < x} → {x : ℚ // 0 < x} → {x : ℚ // 0 < x}) :=
  harmonic.not_rightDivisible (a := one) (b := two) fun x h => by
  have := inv_pos.mpr x.2; norm_num [one, two] at h; exact x.2.ne' h

theorem rigid :
    ¬ Binary.Rigid (fun a b => ⟨2 * a.1 * b.1 / (a.1 + b.1), div_pos (mul_pos (mul_pos zero_lt_two a.2) b.2) (add_pos a.2 b.2)⟩ : {x : ℚ // 0 < x} → {x : ℚ // 0 < x} → {x : ℚ // 0 < x}) :=
  Symmetries.not_rigid_pair (fun x => ⟨2 * x.1, mul_pos two_pos x.2⟩) (fun x => ⟨x.1 / 2, half_pos x.2⟩)
  (fun a => Subtype.ext (by show 2 * a.1 / 2 = a.1; ring)) (fun a => Subtype.ext (by show 2 * (a.1 / 2) = a.1; ring))
  (fun a b => Subtype.ext (by
    show 2 * (2 * a.1 * b.1 / (a.1 + b.1)) = 2 * (2 * a.1) * (2 * b.1) / (2 * a.1 + 2 * b.1)
    have p := (add_pos a.2 b.2).ne'
    rw [← mul_add, show 2 * (2 * a.1) * (2 * b.1) = 2 * (2 * (2 * a.1 * b.1)) by ring, mul_div_mul_left _ _ (by norm_num)]; ring))
  (a := ⟨1, one_pos⟩) fun h => by have h := congrArg Subtype.val h; norm_num at h

end binary.rat_positive.mean_harmonic
