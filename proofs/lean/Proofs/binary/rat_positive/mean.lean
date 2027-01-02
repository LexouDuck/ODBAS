import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.Ring.Rat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Odbas.Averages
import Odbas.Symmetries

/-! (ℚ⁺*, mean) -/

namespace binary.rat_positive.mean
open Odbas

private def one : {x : ℚ // 0 < x} := ⟨1, by norm_num⟩
private def two : {x : ℚ // 0 < x} := ⟨2, by norm_num⟩
private theorem halfway : Averages.Mean (fun a b => ⟨(a.1 + b.1) / 2, div_pos (add_pos a.2 b.2) zero_lt_two⟩ : {x : ℚ // 0 < x} → {x : ℚ // 0 < x} → {x : ℚ // 0 < x})
    Subtype.val one two :=
  ⟨Subtype.ext, fun _ _ => rfl, fun h => by have := congrArg Subtype.val h; norm_num [one, two] at this⟩

theorem well_defined :
    Binary.WellDefined (fun a b => ⟨(a.1 + b.1) / 2, div_pos (add_pos a.2 b.2) zero_lt_two⟩ : {x : ℚ // 0 < x} → {x : ℚ // 0 < x} → {x : ℚ // 0 < x}) :=
  Averages.wellDefined

theorem closed :
    Binary.Closed (fun a b => ⟨(a.1 + b.1) / 2, div_pos (add_pos a.2 b.2) zero_lt_two⟩ : {x : ℚ // 0 < x} → {x : ℚ // 0 < x} → {x : ℚ // 0 < x}) :=
  Averages.closed

theorem unital :
    ¬ Binary.Unital (fun a b => ⟨(a.1 + b.1) / 2, div_pos (add_pos a.2 b.2) zero_lt_two⟩ : {x : ℚ // 0 < x} → {x : ℚ // 0 < x} → {x : ℚ // 0 < x}) :=
  halfway.not_unital

theorem left_unital :
    ¬ Binary.LeftUnital (fun a b => ⟨(a.1 + b.1) / 2, div_pos (add_pos a.2 b.2) zero_lt_two⟩ : {x : ℚ // 0 < x} → {x : ℚ // 0 < x} → {x : ℚ // 0 < x}) :=
  halfway.not_leftUnital

theorem right_unital :
    ¬ Binary.RightUnital (fun a b => ⟨(a.1 + b.1) / 2, div_pos (add_pos a.2 b.2) zero_lt_two⟩ : {x : ℚ // 0 < x} → {x : ℚ // 0 < x} → {x : ℚ // 0 < x}) :=
  halfway.not_rightUnital

theorem inversible :
    ¬ Binary.Inversible (fun a b => ⟨(a.1 + b.1) / 2, div_pos (add_pos a.2 b.2) zero_lt_two⟩ : {x : ℚ // 0 < x} → {x : ℚ // 0 < x} → {x : ℚ // 0 < x}) :=
  halfway.not_inversible

theorem left_inversible :
    ¬ Binary.LeftInversible (fun a b => ⟨(a.1 + b.1) / 2, div_pos (add_pos a.2 b.2) zero_lt_two⟩ : {x : ℚ // 0 < x} → {x : ℚ // 0 < x} → {x : ℚ // 0 < x}) :=
  halfway.not_leftInversible

theorem right_inversible :
    ¬ Binary.RightInversible (fun a b => ⟨(a.1 + b.1) / 2, div_pos (add_pos a.2 b.2) zero_lt_two⟩ : {x : ℚ // 0 < x} → {x : ℚ // 0 < x} → {x : ℚ // 0 < x}) :=
  halfway.not_rightInversible

theorem weakly_inversible :
    ¬ Binary.WeaklyInversible (fun a b => ⟨(a.1 + b.1) / 2, div_pos (add_pos a.2 b.2) zero_lt_two⟩ : {x : ℚ // 0 < x} → {x : ℚ // 0 < x} → {x : ℚ // 0 < x}) :=
  halfway.not_weaklyInversible

theorem regular :
    Binary.Regular (fun a b => ⟨(a.1 + b.1) / 2, div_pos (add_pos a.2 b.2) zero_lt_two⟩ : {x : ℚ // 0 < x} → {x : ℚ // 0 < x} → {x : ℚ // 0 < x}) :=
  Averages.regular halfway.average

theorem uniquely_regular :
    Binary.UniquelyRegular (fun a b => ⟨(a.1 + b.1) / 2, div_pos (add_pos a.2 b.2) zero_lt_two⟩ : {x : ℚ // 0 < x} → {x : ℚ // 0 < x} → {x : ℚ // 0 < x}) :=
  halfway.uniquelyRegular

theorem left_cancellative :
    Binary.LeftCancellative (fun a b => ⟨(a.1 + b.1) / 2, div_pos (add_pos a.2 b.2) zero_lt_two⟩ : {x : ℚ // 0 < x} → {x : ℚ // 0 < x} → {x : ℚ // 0 < x}) :=
  halfway.leftCancellative

theorem right_cancellative :
    Binary.RightCancellative (fun a b => ⟨(a.1 + b.1) / 2, div_pos (add_pos a.2 b.2) zero_lt_two⟩ : {x : ℚ // 0 < x} → {x : ℚ // 0 < x} → {x : ℚ // 0 < x}) :=
  halfway.rightCancellative

theorem associative :
    ¬ Binary.Associative (fun a b => ⟨(a.1 + b.1) / 2, div_pos (add_pos a.2 b.2) zero_lt_two⟩ : {x : ℚ // 0 < x} → {x : ℚ // 0 < x} → {x : ℚ // 0 < x}) :=
  halfway.not_associative

theorem flexible :
    Binary.Flexible (fun a b => ⟨(a.1 + b.1) / 2, div_pos (add_pos a.2 b.2) zero_lt_two⟩ : {x : ℚ // 0 < x} → {x : ℚ // 0 < x} → {x : ℚ // 0 < x}) :=
  Averages.flexible halfway.average

theorem commutative :
    Binary.Commutative (fun a b => ⟨(a.1 + b.1) / 2, div_pos (add_pos a.2 b.2) zero_lt_two⟩ : {x : ℚ // 0 < x} → {x : ℚ // 0 < x} → {x : ℚ // 0 < x}) :=
  Averages.commutative halfway.average

theorem centerless :
    ¬ Binary.Centerless (fun a b => ⟨(a.1 + b.1) / 2, div_pos (add_pos a.2 b.2) zero_lt_two⟩ : {x : ℚ // 0 < x} → {x : ℚ // 0 < x} → {x : ℚ // 0 < x}) :=
  halfway.not_centerless

theorem anticommutative :
    ¬ Binary.Anticommutative (fun a b => ⟨(a.1 + b.1) / 2, div_pos (add_pos a.2 b.2) zero_lt_two⟩ : {x : ℚ // 0 < x} → {x : ℚ // 0 < x} → {x : ℚ // 0 < x}) :=
  halfway.not_anticommutative

theorem left_anticommutative :
    ¬ Binary.LeftAnticommutative (fun a b => ⟨(a.1 + b.1) / 2, div_pos (add_pos a.2 b.2) zero_lt_two⟩ : {x : ℚ // 0 < x} → {x : ℚ // 0 < x} → {x : ℚ // 0 < x}) :=
  halfway.not_leftAnticommutative

theorem right_anticommutative :
    ¬ Binary.RightAnticommutative (fun a b => ⟨(a.1 + b.1) / 2, div_pos (add_pos a.2 b.2) zero_lt_two⟩ : {x : ℚ // 0 < x} → {x : ℚ // 0 < x} → {x : ℚ // 0 < x}) :=
  halfway.not_rightAnticommutative

theorem absorbant :
    ¬ Binary.Absorbant (fun a b => ⟨(a.1 + b.1) / 2, div_pos (add_pos a.2 b.2) zero_lt_two⟩ : {x : ℚ // 0 < x} → {x : ℚ // 0 < x} → {x : ℚ // 0 < x}) :=
  halfway.not_absorbant

theorem left_absorbant :
    ¬ Binary.LeftAbsorbant (fun a b => ⟨(a.1 + b.1) / 2, div_pos (add_pos a.2 b.2) zero_lt_two⟩ : {x : ℚ // 0 < x} → {x : ℚ // 0 < x} → {x : ℚ // 0 < x}) :=
  halfway.not_leftAbsorbant

theorem right_absorbant :
    ¬ Binary.RightAbsorbant (fun a b => ⟨(a.1 + b.1) / 2, div_pos (add_pos a.2 b.2) zero_lt_two⟩ : {x : ℚ // 0 < x} → {x : ℚ // 0 < x} → {x : ℚ // 0 < x}) :=
  halfway.not_rightAbsorbant

theorem idempotent :
    Binary.Idempotent (fun a b => ⟨(a.1 + b.1) / 2, div_pos (add_pos a.2 b.2) zero_lt_two⟩ : {x : ℚ // 0 < x} → {x : ℚ // 0 < x} → {x : ℚ // 0 < x}) :=
  Averages.idempotent halfway.average

theorem conservative :
    ¬ Binary.Conservative (fun a b => ⟨(a.1 + b.1) / 2, div_pos (add_pos a.2 b.2) zero_lt_two⟩ : {x : ℚ // 0 < x} → {x : ℚ // 0 < x} → {x : ℚ // 0 < x}) :=
  halfway.not_conservative

theorem unipotent :
    ¬ Binary.Unipotent (fun a b => ⟨(a.1 + b.1) / 2, div_pos (add_pos a.2 b.2) zero_lt_two⟩ : {x : ℚ // 0 < x} → {x : ℚ // 0 < x} → {x : ℚ // 0 < x}) :=
  halfway.not_unipotent

theorem periodic :
    ¬ Binary.Periodic (fun a b => ⟨(a.1 + b.1) / 2, div_pos (add_pos a.2 b.2) zero_lt_two⟩ : {x : ℚ // 0 < x} → {x : ℚ // 0 < x} → {x : ℚ // 0 < x}) :=
  halfway.not_periodic

theorem left_zeropotent :
    ¬ Binary.LeftZeropotent (fun a b => ⟨(a.1 + b.1) / 2, div_pos (add_pos a.2 b.2) zero_lt_two⟩ : {x : ℚ // 0 < x} → {x : ℚ // 0 < x} → {x : ℚ // 0 < x}) :=
  halfway.not_leftZeropotent

theorem right_zeropotent :
    ¬ Binary.RightZeropotent (fun a b => ⟨(a.1 + b.1) / 2, div_pos (add_pos a.2 b.2) zero_lt_two⟩ : {x : ℚ // 0 < x} → {x : ℚ // 0 < x} → {x : ℚ // 0 < x}) :=
  halfway.not_rightZeropotent

theorem left_unar :
    ¬ Binary.LeftUnar (fun a b => ⟨(a.1 + b.1) / 2, div_pos (add_pos a.2 b.2) zero_lt_two⟩ : {x : ℚ // 0 < x} → {x : ℚ // 0 < x} → {x : ℚ // 0 < x}) :=
  halfway.not_leftUnar

theorem right_unar :
    ¬ Binary.RightUnar (fun a b => ⟨(a.1 + b.1) / 2, div_pos (add_pos a.2 b.2) zero_lt_two⟩ : {x : ℚ // 0 < x} → {x : ℚ // 0 < x} → {x : ℚ // 0 < x}) :=
  halfway.not_rightUnar

theorem left_zero :
    ¬ Binary.LeftZero (fun a b => ⟨(a.1 + b.1) / 2, div_pos (add_pos a.2 b.2) zero_lt_two⟩ : {x : ℚ // 0 < x} → {x : ℚ // 0 < x} → {x : ℚ // 0 < x}) :=
  halfway.not_leftZero

theorem right_zero :
    ¬ Binary.RightZero (fun a b => ⟨(a.1 + b.1) / 2, div_pos (add_pos a.2 b.2) zero_lt_two⟩ : {x : ℚ // 0 < x} → {x : ℚ // 0 < x} → {x : ℚ // 0 < x}) :=
  halfway.not_rightZero

theorem left_autodistributive :
    Binary.LeftAutodistributive (fun a b => ⟨(a.1 + b.1) / 2, div_pos (add_pos a.2 b.2) zero_lt_two⟩ : {x : ℚ // 0 < x} → {x : ℚ // 0 < x} → {x : ℚ // 0 < x}) :=
  Averages.leftAutodistributive halfway.average

theorem right_autodistributive :
    Binary.RightAutodistributive (fun a b => ⟨(a.1 + b.1) / 2, div_pos (add_pos a.2 b.2) zero_lt_two⟩ : {x : ℚ // 0 < x} → {x : ℚ // 0 < x} → {x : ℚ // 0 < x}) :=
  Averages.rightAutodistributive halfway.average

theorem moufang :
    ¬ Binary.Moufang (fun a b => ⟨(a.1 + b.1) / 2, div_pos (add_pos a.2 b.2) zero_lt_two⟩ : {x : ℚ // 0 < x} → {x : ℚ // 0 < x} → {x : ℚ // 0 < x}) :=
  halfway.not_moufang

theorem left_alternative :
    ¬ Binary.LeftAlternative (fun a b => ⟨(a.1 + b.1) / 2, div_pos (add_pos a.2 b.2) zero_lt_two⟩ : {x : ℚ // 0 < x} → {x : ℚ // 0 < x} → {x : ℚ // 0 < x}) :=
  halfway.not_leftAlternative

theorem right_alternative :
    ¬ Binary.RightAlternative (fun a b => ⟨(a.1 + b.1) / 2, div_pos (add_pos a.2 b.2) zero_lt_two⟩ : {x : ℚ // 0 < x} → {x : ℚ // 0 < x} → {x : ℚ // 0 < x}) :=
  halfway.not_rightAlternative

theorem left_semimedial :
    Binary.LeftSemimedial (fun a b => ⟨(a.1 + b.1) / 2, div_pos (add_pos a.2 b.2) zero_lt_two⟩ : {x : ℚ // 0 < x} → {x : ℚ // 0 < x} → {x : ℚ // 0 < x}) :=
  Averages.leftSemimedial halfway.average

theorem right_semimedial :
    Binary.RightSemimedial (fun a b => ⟨(a.1 + b.1) / 2, div_pos (add_pos a.2 b.2) zero_lt_two⟩ : {x : ℚ // 0 < x} → {x : ℚ // 0 < x} → {x : ℚ // 0 < x}) :=
  Averages.rightSemimedial halfway.average

theorem medial :
    Binary.Medial (fun a b => ⟨(a.1 + b.1) / 2, div_pos (add_pos a.2 b.2) zero_lt_two⟩ : {x : ℚ // 0 < x} → {x : ℚ // 0 < x} → {x : ℚ // 0 < x}) :=
  Averages.medial halfway.average

theorem jordan_identity :
    Binary.JordanIdentity (fun a b => ⟨(a.1 + b.1) / 2, div_pos (add_pos a.2 b.2) zero_lt_two⟩ : {x : ℚ // 0 < x} → {x : ℚ // 0 < x} → {x : ℚ // 0 < x}) :=
  Averages.jordanIdentity halfway.average

theorem central :
    ¬ Binary.Central (fun a b => ⟨(a.1 + b.1) / 2, div_pos (add_pos a.2 b.2) zero_lt_two⟩ : {x : ℚ // 0 < x} → {x : ℚ // 0 < x} → {x : ℚ // 0 < x}) :=
  halfway.not_central

theorem left_divisible :
    ¬ Binary.LeftDivisible (fun a b => ⟨(a.1 + b.1) / 2, div_pos (add_pos a.2 b.2) zero_lt_two⟩ : {x : ℚ // 0 < x} → {x : ℚ // 0 < x} → {x : ℚ // 0 < x}) :=
  halfway.not_leftDivisible (a := two) (b := one) fun x h => by
  have := x.2; simp only [one, two] at h; linarith

theorem right_divisible :
    ¬ Binary.RightDivisible (fun a b => ⟨(a.1 + b.1) / 2, div_pos (add_pos a.2 b.2) zero_lt_two⟩ : {x : ℚ // 0 < x} → {x : ℚ // 0 < x} → {x : ℚ // 0 < x}) :=
  halfway.not_rightDivisible (a := two) (b := one) fun x h => by
  have := x.2; simp only [one, two] at h; linarith

theorem rigid :
    ¬ Binary.Rigid (fun a b => ⟨(a.1 + b.1) / 2, div_pos (add_pos a.2 b.2) zero_lt_two⟩ : {x : ℚ // 0 < x} → {x : ℚ // 0 < x} → {x : ℚ // 0 < x}) :=
  Symmetries.not_rigid_pair (fun x => ⟨2 * x.1, mul_pos two_pos x.2⟩) (fun x => ⟨x.1 / 2, half_pos x.2⟩)
  (fun a => Subtype.ext (mul_div_cancel_left₀ a.1 two_ne_zero)) (fun a => Subtype.ext (mul_div_cancel₀ a.1 two_ne_zero))
  (fun a b => Subtype.ext (by show 2 * ((a.1 + b.1) / 2) = (2 * a.1 + 2 * b.1) / 2; ring)) (a := ⟨1, one_pos⟩) fun h => by have h := congrArg Subtype.val h; norm_num at h

end binary.rat_positive.mean
