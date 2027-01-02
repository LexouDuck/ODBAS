import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Odbas.ExceptZero
import Odbas.LeftDivision
import Odbas.LeftRegular
import Odbas.Radicable
import Odbas.RealSymmetries
import Odbas.Repeats
import Odbas.Symmetries
import Proofs.binary.octonion.right_div

/-! (𝕆, \) -/

namespace binary.octonion.left_div
open Odbas Odbas.LeftDivision

theorem well_defined :
    Partial.WellDefined (fun a b c => a ≠ 0 ∧ a⁻¹ * b = c : Odbas.Octonion → Odbas.Octonion → Odbas.Octonion → Prop) :=
  (Mirror.wellDefined (conj _) LeftDivision.pairs).mpr
    binary.octonion.right_div.well_defined

theorem closed :
    ¬ Partial.Closed (fun a b c => a ≠ 0 ∧ a⁻¹ * b = c : Odbas.Octonion → Odbas.Octonion → Odbas.Octonion → Prop) :=
  (Mirror.closed (conj _) LeftDivision.pairs).not.mpr
    binary.octonion.right_div.closed

theorem closed_except :
    Partial.Except.Closed (fun a b c => a ≠ 0 ∧ a⁻¹ * b = c : Odbas.Octonion → Odbas.Octonion → Odbas.Octonion → Prop) 0 :=
  ExceptZero.under_closed

theorem unital :
    ¬ Partial.Unital (fun a b c => a ≠ 0 ∧ a⁻¹ * b = c : Odbas.Octonion → Odbas.Octonion → Odbas.Octonion → Prop) :=
  (Mirror.unital (conj _) LeftDivision.pairs).not.mpr
    binary.octonion.right_div.unital

theorem left_unital :
    Partial.LeftUnital (fun a b c => a ≠ 0 ∧ a⁻¹ * b = c : Odbas.Octonion → Odbas.Octonion → Odbas.Octonion → Prop) :=
  (Mirror.leftUnital (conj _) LeftDivision.pairs).mpr
    binary.octonion.right_div.right_unital

theorem right_unital :
    ¬ Partial.RightUnital (fun a b c => a ≠ 0 ∧ a⁻¹ * b = c : Odbas.Octonion → Odbas.Octonion → Odbas.Octonion → Prop) :=
  (Mirror.rightUnital (conj _) LeftDivision.pairs).not.mpr
    binary.octonion.right_div.left_unital

theorem inversible :
    ¬ Partial.Inversible (fun a b c => a ≠ 0 ∧ a⁻¹ * b = c : Odbas.Octonion → Odbas.Octonion → Odbas.Octonion → Prop) :=
  (Mirror.inversible (conj _) LeftDivision.pairs).not.mpr
    binary.octonion.right_div.inversible

theorem left_inversible :
    ¬ Partial.LeftInversible (fun a b c => a ≠ 0 ∧ a⁻¹ * b = c : Odbas.Octonion → Odbas.Octonion → Odbas.Octonion → Prop) :=
  (Mirror.leftInversible (conj _) LeftDivision.pairs).not.mpr
    binary.octonion.right_div.right_inversible

theorem right_inversible :
    ¬ Partial.RightInversible (fun a b c => a ≠ 0 ∧ a⁻¹ * b = c : Odbas.Octonion → Odbas.Octonion → Odbas.Octonion → Prop) :=
  (Mirror.rightInversible (conj _) LeftDivision.pairs).not.mpr
    binary.octonion.right_div.left_inversible

theorem weakly_inversible :
    ¬ Partial.WeaklyInversible (fun a b c => a ≠ 0 ∧ a⁻¹ * b = c : Odbas.Octonion → Odbas.Octonion → Odbas.Octonion → Prop) :=
  (Mirror.weaklyInversible (conj _) LeftDivision.pairs).not.mpr
    binary.octonion.right_div.weakly_inversible

theorem weakly_inversible_except :
    Partial.Except.WeaklyInversible (fun a b c => a ≠ 0 ∧ a⁻¹ * b = c : Odbas.Octonion → Odbas.Octonion → Odbas.Octonion → Prop) 0 :=
  ExceptZero.under_weaklyInversible one_ne_zero (fun _ => Hypercomplex.inv_mul)

theorem regular :
    ¬ Partial.Regular (fun a b c => a ≠ 0 ∧ a⁻¹ * b = c : Odbas.Octonion → Odbas.Octonion → Odbas.Octonion → Prop) :=
  not_regular

theorem regular_except :
    Partial.Except.Regular (fun a b c => a ≠ 0 ∧ a⁻¹ * b = c : Odbas.Octonion → Odbas.Octonion → Odbas.Octonion → Prop) 0 :=
  ExceptZero.under_regular ExceptZero.ofOctonion

theorem uniquely_regular :
    ¬ Partial.UniquelyRegular (fun a b c => a ≠ 0 ∧ a⁻¹ * b = c : Odbas.Octonion → Odbas.Octonion → Odbas.Octonion → Prop) :=
  not_uniquelyRegular

theorem uniquely_regular_except :
    Partial.Except.UniquelyRegular (fun a b c => a ≠ 0 ∧ a⁻¹ * b = c : Odbas.Octonion → Odbas.Octonion → Odbas.Octonion → Prop) 0 :=
  ExceptZero.under_uniquelyRegular ExceptZero.ofOctonion

theorem left_cancellative :
    Partial.LeftCancellative (fun a b c => a ≠ 0 ∧ a⁻¹ * b = c : Odbas.Octonion → Odbas.Octonion → Odbas.Octonion → Prop) :=
  (Mirror.leftCancellative (conj _) LeftDivision.pairs).mpr
    binary.octonion.right_div.right_cancellative

theorem right_cancellative :
    ¬ Partial.RightCancellative (fun a b c => a ≠ 0 ∧ a⁻¹ * b = c : Odbas.Octonion → Odbas.Octonion → Odbas.Octonion → Prop) :=
  (Mirror.rightCancellative (conj _) LeftDivision.pairs).not.mpr
    binary.octonion.right_div.left_cancellative

theorem right_cancellative_except :
    Partial.Except.RightCancellative (fun a b c => a ≠ 0 ∧ a⁻¹ * b = c : Odbas.Octonion → Odbas.Octonion → Odbas.Octonion → Prop) 0 :=
  ExceptZero.under_rightCancellative ExceptZero.ofOctonion

theorem associative :
    ¬ Partial.Associative (fun a b c => a ≠ 0 ∧ a⁻¹ * b = c : Odbas.Octonion → Odbas.Octonion → Odbas.Octonion → Prop) :=
  (Mirror.associative (conj _) LeftDivision.pairs).not.mpr
    binary.octonion.right_div.associative

theorem flexible :
    ¬ Partial.Flexible (fun a b c => a ≠ 0 ∧ a⁻¹ * b = c : Odbas.Octonion → Odbas.Octonion → Odbas.Octonion → Prop) :=
  (Mirror.flexible (conj _) LeftDivision.pairs).not.mpr
    binary.octonion.right_div.flexible

theorem commutative :
    ¬ Partial.Commutative (fun a b c => a ≠ 0 ∧ a⁻¹ * b = c : Odbas.Octonion → Odbas.Octonion → Odbas.Octonion → Prop) :=
  (Mirror.commutative (conj _) LeftDivision.pairs).not.mpr
    binary.octonion.right_div.commutative

theorem centerless :
    ¬ Partial.Centerless (fun a b c => a ≠ 0 ∧ a⁻¹ * b = c : Odbas.Octonion → Odbas.Octonion → Odbas.Octonion → Prop) :=
  Partial.centerless_of_no_neutral no_neutral

theorem anticommutative :
    ¬ Partial.Anticommutative (fun a b c => a ≠ 0 ∧ a⁻¹ * b = c : Odbas.Octonion → Odbas.Octonion → Odbas.Octonion → Prop) :=
  (Mirror.anticommutative (conj _) LeftDivision.pairs).not.mpr
    binary.octonion.right_div.anticommutative

theorem left_anticommutative :
    ¬ Partial.LeftAnticommutative (fun a b c => a ≠ 0 ∧ a⁻¹ * b = c : Odbas.Octonion → Odbas.Octonion → Odbas.Octonion → Prop) :=
  (Mirror.leftAnticommutative (conj _) LeftDivision.pairs).not.mpr
    binary.octonion.right_div.right_anticommutative

theorem right_anticommutative :
    ¬ Partial.RightAnticommutative (fun a b c => a ≠ 0 ∧ a⁻¹ * b = c : Odbas.Octonion → Odbas.Octonion → Odbas.Octonion → Prop) :=
  (Mirror.rightAnticommutative (conj _) LeftDivision.pairs).not.mpr
    binary.octonion.right_div.left_anticommutative

theorem absorbant :
    ¬ Partial.Absorbant (fun a b c => a ≠ 0 ∧ a⁻¹ * b = c : Odbas.Octonion → Odbas.Octonion → Odbas.Octonion → Prop) :=
  (Mirror.absorbant (conj _) LeftDivision.pairs).not.mpr
    binary.octonion.right_div.absorbant

theorem left_absorbant :
    ¬ Partial.LeftAbsorbant (fun a b c => a ≠ 0 ∧ a⁻¹ * b = c : Odbas.Octonion → Odbas.Octonion → Odbas.Octonion → Prop) :=
  (Mirror.leftAbsorbant (conj _) LeftDivision.pairs).not.mpr
    binary.octonion.right_div.right_absorbant

theorem right_absorbant :
    ¬ Partial.RightAbsorbant (fun a b c => a ≠ 0 ∧ a⁻¹ * b = c : Odbas.Octonion → Odbas.Octonion → Odbas.Octonion → Prop) :=
  (Mirror.rightAbsorbant (conj _) LeftDivision.pairs).not.mpr
    binary.octonion.right_div.left_absorbant

theorem right_absorbant_where_defined :
    Partial.WhereDefined.RightAbsorbant (fun a b c => a ≠ 0 ∧ a⁻¹ * b = c : Odbas.Octonion → Odbas.Octonion → Odbas.Octonion → Prop) :=
  ExceptZero.under_rightAbsorbant one_ne_zero

theorem idempotent :
    ¬ Partial.Idempotent (fun a b c => a ≠ 0 ∧ a⁻¹ * b = c : Odbas.Octonion → Odbas.Octonion → Odbas.Octonion → Prop) :=
  (Mirror.idempotent (conj _) LeftDivision.pairs).not.mpr
    binary.octonion.right_div.idempotent

theorem conservative :
    ¬ Partial.Conservative (fun a b c => a ≠ 0 ∧ a⁻¹ * b = c : Odbas.Octonion → Odbas.Octonion → Odbas.Octonion → Prop) :=
  (Mirror.conservative (conj _) LeftDivision.pairs).not.mpr
    binary.octonion.right_div.conservative

theorem unipotent :
    ¬ Partial.Unipotent (fun a b c => a ≠ 0 ∧ a⁻¹ * b = c : Odbas.Octonion → Odbas.Octonion → Odbas.Octonion → Prop) :=
  (Mirror.unipotent (conj _) LeftDivision.pairs).not.mpr
    binary.octonion.right_div.unipotent

theorem unipotent_where_defined :
    Partial.WhereDefined.Unipotent (fun a b c => a ≠ 0 ∧ a⁻¹ * b = c : Odbas.Octonion → Odbas.Octonion → Odbas.Octonion → Prop) :=
  ExceptZero.under_unipotent (fun _ => Hypercomplex.inv_mul)

theorem periodic :
    ¬ Partial.Periodic (fun a b c => a ≠ 0 ∧ a⁻¹ * b = c : Odbas.Octonion → Odbas.Octonion → Odbas.Octonion → Prop) :=
  Partial.periodic_of_no_neutral no_neutral

theorem left_zeropotent :
    ¬ Partial.LeftZeropotent (fun a b c => a ≠ 0 ∧ a⁻¹ * b = c : Odbas.Octonion → Odbas.Octonion → Odbas.Octonion → Prop) :=
  (Mirror.leftZeropotent (conj _) LeftDivision.pairs).not.mpr
    binary.octonion.right_div.right_zeropotent

theorem right_zeropotent :
    ¬ Partial.RightZeropotent (fun a b c => a ≠ 0 ∧ a⁻¹ * b = c : Odbas.Octonion → Odbas.Octonion → Odbas.Octonion → Prop) :=
  (Mirror.rightZeropotent (conj _) LeftDivision.pairs).not.mpr
    binary.octonion.right_div.left_zeropotent

theorem left_unar :
    ¬ Partial.LeftUnar (fun a b c => a ≠ 0 ∧ a⁻¹ * b = c : Odbas.Octonion → Odbas.Octonion → Odbas.Octonion → Prop) :=
  (Mirror.leftUnar (conj _) LeftDivision.pairs).not.mpr
    binary.octonion.right_div.right_unar

theorem right_unar :
    ¬ Partial.RightUnar (fun a b c => a ≠ 0 ∧ a⁻¹ * b = c : Odbas.Octonion → Odbas.Octonion → Odbas.Octonion → Prop) :=
  (Mirror.rightUnar (conj _) LeftDivision.pairs).not.mpr
    binary.octonion.right_div.left_unar

theorem left_zero :
    ¬ Partial.LeftZero (fun a b c => a ≠ 0 ∧ a⁻¹ * b = c : Odbas.Octonion → Odbas.Octonion → Odbas.Octonion → Prop) :=
  (Mirror.leftZero (conj _) LeftDivision.pairs).not.mpr
    binary.octonion.right_div.right_zero

theorem right_zero :
    ¬ Partial.RightZero (fun a b c => a ≠ 0 ∧ a⁻¹ * b = c : Odbas.Octonion → Odbas.Octonion → Odbas.Octonion → Prop) :=
  (Mirror.rightZero (conj _) LeftDivision.pairs).not.mpr
    binary.octonion.right_div.left_zero

theorem left_autodistributive :
    ¬ Partial.LeftAutodistributive (fun a b c => a ≠ 0 ∧ a⁻¹ * b = c : Odbas.Octonion → Odbas.Octonion → Odbas.Octonion → Prop) :=
  (Mirror.leftAutodistributive (conj _) LeftDivision.pairs).not.mpr
    binary.octonion.right_div.right_autodistributive

theorem right_autodistributive :
    ¬ Partial.RightAutodistributive (fun a b c => a ≠ 0 ∧ a⁻¹ * b = c : Odbas.Octonion → Odbas.Octonion → Odbas.Octonion → Prop) :=
  (Mirror.rightAutodistributive (conj _) LeftDivision.pairs).not.mpr
    binary.octonion.right_div.left_autodistributive

theorem power_associative :
    ¬ Partial.PowerAssociative (fun a b c => a ≠ 0 ∧ a⁻¹ * b = c : Odbas.Octonion → Odbas.Octonion → Odbas.Octonion → Prop) :=
  not_powerAssociative pairs_reals

theorem moufang :
    ¬ Partial.Moufang (fun a b c => a ≠ 0 ∧ a⁻¹ * b = c : Odbas.Octonion → Odbas.Octonion → Odbas.Octonion → Prop) :=
  not_moufang pairs_reals

theorem left_alternative :
    ¬ Partial.LeftAlternative (fun a b c => a ≠ 0 ∧ a⁻¹ * b = c : Odbas.Octonion → Odbas.Octonion → Odbas.Octonion → Prop) :=
  (Mirror.leftAlternative (conj _) LeftDivision.pairs).not.mpr
    binary.octonion.right_div.right_alternative

theorem right_alternative :
    ¬ Partial.RightAlternative (fun a b c => a ≠ 0 ∧ a⁻¹ * b = c : Odbas.Octonion → Odbas.Octonion → Odbas.Octonion → Prop) :=
  (Mirror.rightAlternative (conj _) LeftDivision.pairs).not.mpr
    binary.octonion.right_div.left_alternative

theorem left_semimedial :
    ¬ Partial.LeftSemimedial (fun a b c => a ≠ 0 ∧ a⁻¹ * b = c : Odbas.Octonion → Odbas.Octonion → Odbas.Octonion → Prop) :=
  (Mirror.leftSemimedial (conj _) LeftDivision.pairs).not.mpr
    binary.octonion.right_div.right_semimedial

theorem right_semimedial :
    ¬ Partial.RightSemimedial (fun a b c => a ≠ 0 ∧ a⁻¹ * b = c : Odbas.Octonion → Odbas.Octonion → Odbas.Octonion → Prop) :=
  (Mirror.rightSemimedial (conj _) LeftDivision.pairs).not.mpr
    binary.octonion.right_div.left_semimedial

theorem medial :
    ¬ Partial.Medial (fun a b c => a ≠ 0 ∧ a⁻¹ * b = c : Odbas.Octonion → Odbas.Octonion → Odbas.Octonion → Prop) :=
  (Mirror.medial (conj _) LeftDivision.pairs).not.mpr
    binary.octonion.right_div.medial

theorem jordan_identity :
    ¬ Partial.JordanIdentity (fun a b c => a ≠ 0 ∧ a⁻¹ * b = c : Odbas.Octonion → Odbas.Octonion → Odbas.Octonion → Prop) :=
  not_jordanIdentity pairs_reals

theorem central :
    ¬ Partial.Central (fun a b c => a ≠ 0 ∧ a⁻¹ * b = c : Odbas.Octonion → Odbas.Octonion → Odbas.Octonion → Prop) :=
  (Mirror.central (conj _) LeftDivision.pairs).not.mpr
    binary.octonion.right_div.central

theorem left_divisible :
    ¬ Partial.LeftDivisible (fun a b c => a ≠ 0 ∧ a⁻¹ * b = c : Odbas.Octonion → Odbas.Octonion → Odbas.Octonion → Prop) :=
  (Mirror.leftDivisible (conj _) LeftDivision.pairs).not.mpr
    binary.octonion.right_div.right_divisible

theorem left_divisible_except :
    Partial.Except.LeftDivisible (fun a b c => a ≠ 0 ∧ a⁻¹ * b = c : Odbas.Octonion → Odbas.Octonion → Odbas.Octonion → Prop) 0 :=
  ExceptZero.under_leftDivisible ExceptZero.ofOctonion

theorem right_divisible :
    ¬ Partial.RightDivisible (fun a b c => a ≠ 0 ∧ a⁻¹ * b = c : Odbas.Octonion → Odbas.Octonion → Odbas.Octonion → Prop) :=
  (Mirror.rightDivisible (conj _) LeftDivision.pairs).not.mpr
    binary.octonion.right_div.left_divisible

theorem right_divisible_except :
    Partial.Except.RightDivisible (fun a b c => a ≠ 0 ∧ a⁻¹ * b = c : Odbas.Octonion → Odbas.Octonion → Odbas.Octonion → Prop) 0 :=
  ExceptZero.under_rightDivisible ExceptZero.ofOctonion

theorem left_involutory :
    ¬ Partial.LeftInvolutory (fun a b c => a ≠ 0 ∧ a⁻¹ * b = c : Odbas.Octonion → Odbas.Octonion → Odbas.Octonion → Prop) :=
  Repeats.not_closed closed

theorem torsion_free :
    ¬ Partial.TorsionFree (fun a b c => a ≠ 0 ∧ a⁻¹ * b = c : Odbas.Octonion → Odbas.Octonion → Odbas.Octonion → Prop) :=
  Repeats.not_unital well_defined unital

theorem diassociative :
    ¬ Partial.Diassociative (fun a b c => a ≠ 0 ∧ a⁻¹ * b = c : Odbas.Octonion → Odbas.Octonion → Odbas.Octonion → Prop) :=
  Repeats.not_flexible flexible

theorem functionally_complete :
    ¬ Partial.FunctionallyComplete (fun a b c => a ≠ 0 ∧ a⁻¹ * b = c : Odbas.Octonion → Odbas.Octonion → Odbas.Octonion → Prop) :=
  Repeats.not_complete_of (z := 0) (b := 1) (fun _ h => absurd rfl h.1) one_ne_zero

theorem semisymmetric :
    ¬ Partial.Semisymmetric (fun a b c => a ≠ 0 ∧ a⁻¹ * b = c : Odbas.Octonion → Odbas.Octonion → Odbas.Octonion → Prop) :=
  Partial.not_semisymmetric_of closed

theorem inverse_property :
    ¬ Partial.InverseProperty (fun a b c => a ≠ 0 ∧ a⁻¹ * b = c : Odbas.Octonion → Odbas.Octonion → Odbas.Octonion → Prop) :=
  Partial.not_inverseProperty_of closed

theorem nilpotent :
    ¬ Partial.Nilpotent (fun a b c => a ≠ 0 ∧ a⁻¹ * b = c : Odbas.Octonion → Odbas.Octonion → Odbas.Octonion → Prop) :=
  Partial.not_nilpotent_of closed

theorem solvable :
    ¬ Partial.Solvable (fun a b c => a ≠ 0 ∧ a⁻¹ * b = c : Odbas.Octonion → Odbas.Octonion → Odbas.Octonion → Prop) :=
  Partial.not_solvable_of closed

theorem simple :
    ¬ Partial.Simple (fun a b c => a ≠ 0 ∧ a⁻¹ * b = c : Odbas.Octonion → Odbas.Octonion → Odbas.Octonion → Prop) :=
  Partial.not_simple_of closed

private theorem inv_neg : (-1 : Octonion)⁻¹ = -1 := by
  have h := Hypercomplex.mul_inv (a := (-1 : Octonion)) (neg_ne_zero.mpr one_ne_zero)
  rw [neg_mul, _root_.one_mul] at h; exact neg_eq_iff_eq_neg.mp h

theorem left_regular :
    ¬ Partial.LeftRegular (fun a b c => a ≠ 0 ∧ a⁻¹ * b = c : Odbas.Octonion → Odbas.Octonion → Odbas.Octonion → Prop) :=
  LeftRegular.not_of well_defined (a := -1) (b := 1) (v := -1) ⟨neg_ne_zero.mpr one_ne_zero, by rw [inv_neg, _root_.mul_one]⟩
    (fun h => by
      have h := h.2; rw [inv_neg, neg_mul_neg, _root_.mul_one] at h
      have k : (1 + 1) • (1 : Octonion) = 0 := by rw [succ_nsmul, one_nsmul]; exact eq_neg_iff_add_eq_zero.mp h
      exact Hypercomplex.nsmul_ne 1 k)

theorem radicable :
    ¬ Partial.Radicable (fun a b c => a ≠ 0 ∧ a⁻¹ * b = c : Odbas.Octonion → Odbas.Octonion → Odbas.Octonion → Prop) :=
  Radicable.Parts.not_square (a := 0) fun x ⟨b, e⟩ => by rw [Hypercomplex.inv_mul b] at e; exact one_ne_zero e

theorem rigid :
    ¬ Partial.Rigid (fun a b c => a ≠ 0 ∧ a⁻¹ * b = c : Odbas.Octonion → Odbas.Octonion → Odbas.Octonion → Prop) :=
  Symmetries.pairs_left

end binary.octonion.left_div
