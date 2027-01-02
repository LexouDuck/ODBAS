import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Odbas.LeftRegular
import Odbas.NearMisses
import Odbas.Radicable
import Odbas.Repeats
import Odbas.Speeds
import Odbas.Symmetries
import Odbas.Torsion

/-! ([-1;1], ⊕_E) -/

namespace binary.interval_11.add_speeds
open Odbas

theorem well_defined : Partial.WellDefined Odbas.Speeds.add := Speeds.wellDefined

theorem closed : ¬ Partial.Closed Odbas.Speeds.add := Speeds.not_closed

theorem unital : Partial.Unital Odbas.Speeds.add := Speeds.unital

theorem left_unital : Partial.LeftUnital Odbas.Speeds.add := Speeds.leftUnital

theorem right_unital : Partial.RightUnital Odbas.Speeds.add := Speeds.rightUnital

theorem inversible : ¬ Partial.Inversible Odbas.Speeds.add := Speeds.not_inversible

theorem left_inversible : ¬ Partial.LeftInversible Odbas.Speeds.add := Speeds.not_leftInversible

theorem right_inversible : ¬ Partial.RightInversible Odbas.Speeds.add :=
  Speeds.not_rightInversible

theorem weakly_inversible : ¬ Partial.WeaklyInversible Odbas.Speeds.add :=
  Speeds.not_weaklyInversible

theorem regular : Partial.Regular Odbas.Speeds.add := Speeds.regular

theorem uniquely_regular : Partial.UniquelyRegular Odbas.Speeds.add := Speeds.uniquelyRegular

theorem left_cancellative : ¬ Partial.LeftCancellative Odbas.Speeds.add :=
  Speeds.not_leftCancellative

theorem right_cancellative : ¬ Partial.RightCancellative Odbas.Speeds.add :=
  Speeds.not_rightCancellative

theorem associative : Partial.Associative Odbas.Speeds.add := Speeds.associative

theorem flexible : Partial.Flexible Odbas.Speeds.add := Speeds.flexible

theorem commutative : Partial.Commutative Odbas.Speeds.add := Speeds.commutative

theorem centerless : ¬ Partial.Centerless Odbas.Speeds.add := Speeds.not_centerless

theorem anticommutative : ¬ Partial.Anticommutative Odbas.Speeds.add := Speeds.not_anticommutative

theorem left_anticommutative : ¬ Partial.LeftAnticommutative Odbas.Speeds.add :=
  Speeds.not_leftAnticommutative

theorem right_anticommutative : ¬ Partial.RightAnticommutative Odbas.Speeds.add :=
  Speeds.not_rightAnticommutative

theorem absorbant : ¬ Partial.Absorbant Odbas.Speeds.add := Speeds.not_absorbant

theorem absorbant_where_defined : Partial.WhereDefined.Absorbant Odbas.Speeds.add :=
  Speeds.absorbant_where_defined

theorem left_absorbant : ¬ Partial.LeftAbsorbant Odbas.Speeds.add := Speeds.not_leftAbsorbant

theorem left_absorbant_where_defined : Partial.WhereDefined.LeftAbsorbant Odbas.Speeds.add :=
  Speeds.leftAbsorbant_where_defined

theorem right_absorbant : ¬ Partial.RightAbsorbant Odbas.Speeds.add := Speeds.not_rightAbsorbant

theorem right_absorbant_where_defined : Partial.WhereDefined.RightAbsorbant Odbas.Speeds.add :=
  Speeds.rightAbsorbant_where_defined

theorem idempotent : ¬ Partial.Idempotent Odbas.Speeds.add := Speeds.not_idempotent

theorem conservative : ¬ Partial.Conservative Odbas.Speeds.add := Speeds.not_conservative

theorem unipotent : ¬ Partial.Unipotent Odbas.Speeds.add := Speeds.not_unipotent

theorem periodic : ¬ Partial.Periodic Odbas.Speeds.add := Speeds.not_periodic

theorem left_zeropotent : ¬ Partial.LeftZeropotent Odbas.Speeds.add := Speeds.not_leftZeropotent

theorem right_zeropotent : ¬ Partial.RightZeropotent Odbas.Speeds.add :=
  Speeds.not_rightZeropotent

theorem left_unar : ¬ Partial.LeftUnar Odbas.Speeds.add := Speeds.not_leftUnar

theorem right_unar : ¬ Partial.RightUnar Odbas.Speeds.add := Speeds.not_rightUnar

theorem left_zero : ¬ Partial.LeftZero Odbas.Speeds.add := Speeds.not_leftZero

theorem right_zero : ¬ Partial.RightZero Odbas.Speeds.add := Speeds.not_rightZero

theorem left_autodistributive : ¬ Partial.LeftAutodistributive Odbas.Speeds.add :=
  Speeds.not_leftAutodistributive

theorem right_autodistributive : ¬ Partial.RightAutodistributive Odbas.Speeds.add :=
  Speeds.not_rightAutodistributive

theorem moufang : Partial.Moufang Odbas.Speeds.add := Speeds.moufang

theorem left_alternative : Partial.LeftAlternative Odbas.Speeds.add := Speeds.leftAlternative

theorem right_alternative : Partial.RightAlternative Odbas.Speeds.add := Speeds.rightAlternative

theorem power_associative : Partial.PowerAssociative Odbas.Speeds.add := Speeds.powerAssociative

theorem left_semimedial : Partial.LeftSemimedial Odbas.Speeds.add := Speeds.leftSemimedial

theorem right_semimedial : Partial.RightSemimedial Odbas.Speeds.add := Speeds.rightSemimedial

theorem medial : Partial.Medial Odbas.Speeds.add := Speeds.medial

theorem jordan_identity : Partial.JordanIdentity Odbas.Speeds.add := Speeds.jordanIdentity

theorem central : ¬ Partial.Central Odbas.Speeds.add := Speeds.not_central

theorem left_divisible : ¬ Partial.LeftDivisible Odbas.Speeds.add := Speeds.not_leftDivisible

theorem right_divisible : ¬ Partial.RightDivisible Odbas.Speeds.add := Speeds.not_rightDivisible

theorem left_involutory : ¬ Partial.LeftInvolutory Odbas.Speeds.add :=
  Repeats.not_closed closed

theorem torsion_free : Partial.TorsionFree Odbas.Speeds.add :=
  Torsion.interval_speeds

theorem diassociative : Partial.Diassociative Odbas.Speeds.add :=
  Repeats.associative associative

theorem functionally_complete : ¬ Partial.FunctionallyComplete Odbas.Speeds.add :=
  Repeats.not_complete_of (z := ⟨0, by norm_num⟩) (b := ⟨1 / 2, by norm_num⟩) (fun v h => Subtype.ext (by
    have h : ((0 : ℝ) + 0) / (1 + 0 * 0) = v.1 := h.2; rw [← h]; norm_num)) fun h => by have h := congrArg Subtype.val h; norm_num at h

theorem semisymmetric : ¬ Partial.Semisymmetric Odbas.Speeds.add :=
  Partial.not_semisymmetric_of closed

theorem inverse_property : ¬ Partial.InverseProperty Odbas.Speeds.add :=
  Partial.not_inverseProperty_of closed

theorem nilpotent : ¬ Partial.Nilpotent Odbas.Speeds.add :=
  Partial.not_nilpotent_of closed

theorem solvable : ¬ Partial.Solvable Odbas.Speeds.add :=
  Partial.not_solvable_of closed

theorem simple : ¬ Partial.Simple Odbas.Speeds.add :=
  Partial.not_simple_of closed

theorem left_regular : ¬ Partial.LeftRegular Odbas.Speeds.add :=
  LeftRegular.not_of_unital well_defined right_unital idempotent

theorem radicable : Partial.Radicable Odbas.Speeds.add :=
  Radicable.Parts.speeds

theorem rigid : ¬ Partial.Rigid Odbas.Speeds.add :=
  Symmetries.not_rigid_part (fun x => ⟨-x.1, by linarith [x.2.2], by linarith [x.2.1]⟩) (fun a => Subtype.ext (neg_neg a.1)) (fun a b v ⟨n, e⟩ => ⟨by show 1 + -a.1 * -b.1 ≠ 0; rwa [neg_mul_neg], by show (-a.1 + -b.1) / (1 + -a.1 * -b.1) = -v.1; rw [neg_mul_neg, ← neg_add, neg_div, e]⟩) (a := ⟨1 / 2, by norm_num⟩) fun h => by have h := congrArg Subtype.val h; norm_num at h

end binary.interval_11.add_speeds
