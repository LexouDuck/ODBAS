import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Odbas.ExceptZero
import Odbas.LeftDivision
import Odbas.LeftRegular
import Odbas.Radicable
import Odbas.Repeats
import Odbas.Symmetries
import Proofs.binary.quaternion.right_div

/-! (ℍ, \) -/

namespace binary.quaternion.left_div
open Odbas Odbas.LeftDivision

theorem well_defined :
    Partial.WellDefined (fun a b c => a ≠ 0 ∧ a⁻¹ * b = c : Quaternion ℝ → Quaternion ℝ → Quaternion ℝ → Prop) :=
  (Mirror.wellDefined (conj _) LeftDivision.quaternion).mpr
    binary.quaternion.right_div.well_defined

theorem closed :
    ¬ Partial.Closed (fun a b c => a ≠ 0 ∧ a⁻¹ * b = c : Quaternion ℝ → Quaternion ℝ → Quaternion ℝ → Prop) :=
  (Mirror.closed (conj _) LeftDivision.quaternion).not.mpr
    binary.quaternion.right_div.closed

theorem closed_except :
    Partial.Except.Closed (fun a b c => a ≠ 0 ∧ a⁻¹ * b = c : Quaternion ℝ → Quaternion ℝ → Quaternion ℝ → Prop) 0 :=
  ExceptZero.under_closed

theorem unital :
    ¬ Partial.Unital (fun a b c => a ≠ 0 ∧ a⁻¹ * b = c : Quaternion ℝ → Quaternion ℝ → Quaternion ℝ → Prop) :=
  (Mirror.unital (conj _) LeftDivision.quaternion).not.mpr
    binary.quaternion.right_div.unital

theorem left_unital :
    Partial.LeftUnital (fun a b c => a ≠ 0 ∧ a⁻¹ * b = c : Quaternion ℝ → Quaternion ℝ → Quaternion ℝ → Prop) :=
  (Mirror.leftUnital (conj _) LeftDivision.quaternion).mpr
    binary.quaternion.right_div.right_unital

theorem right_unital :
    ¬ Partial.RightUnital (fun a b c => a ≠ 0 ∧ a⁻¹ * b = c : Quaternion ℝ → Quaternion ℝ → Quaternion ℝ → Prop) :=
  (Mirror.rightUnital (conj _) LeftDivision.quaternion).not.mpr
    binary.quaternion.right_div.left_unital

theorem inversible :
    ¬ Partial.Inversible (fun a b c => a ≠ 0 ∧ a⁻¹ * b = c : Quaternion ℝ → Quaternion ℝ → Quaternion ℝ → Prop) :=
  (Mirror.inversible (conj _) LeftDivision.quaternion).not.mpr
    binary.quaternion.right_div.inversible

theorem left_inversible :
    ¬ Partial.LeftInversible (fun a b c => a ≠ 0 ∧ a⁻¹ * b = c : Quaternion ℝ → Quaternion ℝ → Quaternion ℝ → Prop) :=
  (Mirror.leftInversible (conj _) LeftDivision.quaternion).not.mpr
    binary.quaternion.right_div.right_inversible

theorem right_inversible :
    ¬ Partial.RightInversible (fun a b c => a ≠ 0 ∧ a⁻¹ * b = c : Quaternion ℝ → Quaternion ℝ → Quaternion ℝ → Prop) :=
  (Mirror.rightInversible (conj _) LeftDivision.quaternion).not.mpr
    binary.quaternion.right_div.left_inversible

theorem weakly_inversible :
    ¬ Partial.WeaklyInversible (fun a b c => a ≠ 0 ∧ a⁻¹ * b = c : Quaternion ℝ → Quaternion ℝ → Quaternion ℝ → Prop) :=
  (Mirror.weaklyInversible (conj _) LeftDivision.quaternion).not.mpr
    binary.quaternion.right_div.weakly_inversible

theorem weakly_inversible_except :
    Partial.Except.WeaklyInversible (fun a b c => a ≠ 0 ∧ a⁻¹ * b = c : Quaternion ℝ → Quaternion ℝ → Quaternion ℝ → Prop) 0 :=
  ExceptZero.under_weaklyInversible one_ne_zero (fun _ => inv_mul_cancel₀)

theorem regular :
    ¬ Partial.Regular (fun a b c => a ≠ 0 ∧ a⁻¹ * b = c : Quaternion ℝ → Quaternion ℝ → Quaternion ℝ → Prop) :=
  not_regular

theorem regular_except :
    Partial.Except.Regular (fun a b c => a ≠ 0 ∧ a⁻¹ * b = c : Quaternion ℝ → Quaternion ℝ → Quaternion ℝ → Prop) 0 :=
  ExceptZero.under_regular ExceptZero.ofField

theorem uniquely_regular :
    ¬ Partial.UniquelyRegular (fun a b c => a ≠ 0 ∧ a⁻¹ * b = c : Quaternion ℝ → Quaternion ℝ → Quaternion ℝ → Prop) :=
  not_uniquelyRegular

theorem uniquely_regular_except :
    Partial.Except.UniquelyRegular (fun a b c => a ≠ 0 ∧ a⁻¹ * b = c : Quaternion ℝ → Quaternion ℝ → Quaternion ℝ → Prop) 0 :=
  ExceptZero.under_uniquelyRegular ExceptZero.ofField

theorem left_cancellative :
    Partial.LeftCancellative (fun a b c => a ≠ 0 ∧ a⁻¹ * b = c : Quaternion ℝ → Quaternion ℝ → Quaternion ℝ → Prop) :=
  (Mirror.leftCancellative (conj _) LeftDivision.quaternion).mpr
    binary.quaternion.right_div.right_cancellative

theorem right_cancellative :
    ¬ Partial.RightCancellative (fun a b c => a ≠ 0 ∧ a⁻¹ * b = c : Quaternion ℝ → Quaternion ℝ → Quaternion ℝ → Prop) :=
  (Mirror.rightCancellative (conj _) LeftDivision.quaternion).not.mpr
    binary.quaternion.right_div.left_cancellative

theorem right_cancellative_except :
    Partial.Except.RightCancellative (fun a b c => a ≠ 0 ∧ a⁻¹ * b = c : Quaternion ℝ → Quaternion ℝ → Quaternion ℝ → Prop) 0 :=
  ExceptZero.under_rightCancellative ExceptZero.ofField

theorem associative :
    ¬ Partial.Associative (fun a b c => a ≠ 0 ∧ a⁻¹ * b = c : Quaternion ℝ → Quaternion ℝ → Quaternion ℝ → Prop) :=
  (Mirror.associative (conj _) LeftDivision.quaternion).not.mpr
    binary.quaternion.right_div.associative

theorem flexible :
    ¬ Partial.Flexible (fun a b c => a ≠ 0 ∧ a⁻¹ * b = c : Quaternion ℝ → Quaternion ℝ → Quaternion ℝ → Prop) :=
  (Mirror.flexible (conj _) LeftDivision.quaternion).not.mpr
    binary.quaternion.right_div.flexible

theorem commutative :
    ¬ Partial.Commutative (fun a b c => a ≠ 0 ∧ a⁻¹ * b = c : Quaternion ℝ → Quaternion ℝ → Quaternion ℝ → Prop) :=
  (Mirror.commutative (conj _) LeftDivision.quaternion).not.mpr
    binary.quaternion.right_div.commutative

theorem centerless :
    ¬ Partial.Centerless (fun a b c => a ≠ 0 ∧ a⁻¹ * b = c : Quaternion ℝ → Quaternion ℝ → Quaternion ℝ → Prop) :=
  Partial.centerless_of_no_neutral no_neutral

theorem anticommutative :
    ¬ Partial.Anticommutative (fun a b c => a ≠ 0 ∧ a⁻¹ * b = c : Quaternion ℝ → Quaternion ℝ → Quaternion ℝ → Prop) :=
  (Mirror.anticommutative (conj _) LeftDivision.quaternion).not.mpr
    binary.quaternion.right_div.anticommutative

theorem left_anticommutative :
    ¬ Partial.LeftAnticommutative (fun a b c => a ≠ 0 ∧ a⁻¹ * b = c : Quaternion ℝ → Quaternion ℝ → Quaternion ℝ → Prop) :=
  (Mirror.leftAnticommutative (conj _) LeftDivision.quaternion).not.mpr
    binary.quaternion.right_div.right_anticommutative

theorem right_anticommutative :
    ¬ Partial.RightAnticommutative (fun a b c => a ≠ 0 ∧ a⁻¹ * b = c : Quaternion ℝ → Quaternion ℝ → Quaternion ℝ → Prop) :=
  (Mirror.rightAnticommutative (conj _) LeftDivision.quaternion).not.mpr
    binary.quaternion.right_div.left_anticommutative

theorem absorbant :
    ¬ Partial.Absorbant (fun a b c => a ≠ 0 ∧ a⁻¹ * b = c : Quaternion ℝ → Quaternion ℝ → Quaternion ℝ → Prop) :=
  (Mirror.absorbant (conj _) LeftDivision.quaternion).not.mpr
    binary.quaternion.right_div.absorbant

theorem left_absorbant :
    ¬ Partial.LeftAbsorbant (fun a b c => a ≠ 0 ∧ a⁻¹ * b = c : Quaternion ℝ → Quaternion ℝ → Quaternion ℝ → Prop) :=
  (Mirror.leftAbsorbant (conj _) LeftDivision.quaternion).not.mpr
    binary.quaternion.right_div.right_absorbant

theorem right_absorbant :
    ¬ Partial.RightAbsorbant (fun a b c => a ≠ 0 ∧ a⁻¹ * b = c : Quaternion ℝ → Quaternion ℝ → Quaternion ℝ → Prop) :=
  (Mirror.rightAbsorbant (conj _) LeftDivision.quaternion).not.mpr
    binary.quaternion.right_div.left_absorbant

theorem right_absorbant_where_defined :
    Partial.WhereDefined.RightAbsorbant (fun a b c => a ≠ 0 ∧ a⁻¹ * b = c : Quaternion ℝ → Quaternion ℝ → Quaternion ℝ → Prop) :=
  ExceptZero.under_rightAbsorbant one_ne_zero

theorem idempotent :
    ¬ Partial.Idempotent (fun a b c => a ≠ 0 ∧ a⁻¹ * b = c : Quaternion ℝ → Quaternion ℝ → Quaternion ℝ → Prop) :=
  (Mirror.idempotent (conj _) LeftDivision.quaternion).not.mpr
    binary.quaternion.right_div.idempotent

theorem conservative :
    ¬ Partial.Conservative (fun a b c => a ≠ 0 ∧ a⁻¹ * b = c : Quaternion ℝ → Quaternion ℝ → Quaternion ℝ → Prop) :=
  (Mirror.conservative (conj _) LeftDivision.quaternion).not.mpr
    binary.quaternion.right_div.conservative

theorem unipotent :
    ¬ Partial.Unipotent (fun a b c => a ≠ 0 ∧ a⁻¹ * b = c : Quaternion ℝ → Quaternion ℝ → Quaternion ℝ → Prop) :=
  (Mirror.unipotent (conj _) LeftDivision.quaternion).not.mpr
    binary.quaternion.right_div.unipotent

theorem unipotent_where_defined :
    Partial.WhereDefined.Unipotent (fun a b c => a ≠ 0 ∧ a⁻¹ * b = c : Quaternion ℝ → Quaternion ℝ → Quaternion ℝ → Prop) :=
  ExceptZero.under_unipotent (fun _ => inv_mul_cancel₀)

theorem periodic :
    ¬ Partial.Periodic (fun a b c => a ≠ 0 ∧ a⁻¹ * b = c : Quaternion ℝ → Quaternion ℝ → Quaternion ℝ → Prop) :=
  Partial.periodic_of_no_neutral no_neutral

theorem left_zeropotent :
    ¬ Partial.LeftZeropotent (fun a b c => a ≠ 0 ∧ a⁻¹ * b = c : Quaternion ℝ → Quaternion ℝ → Quaternion ℝ → Prop) :=
  (Mirror.leftZeropotent (conj _) LeftDivision.quaternion).not.mpr
    binary.quaternion.right_div.right_zeropotent

theorem right_zeropotent :
    ¬ Partial.RightZeropotent (fun a b c => a ≠ 0 ∧ a⁻¹ * b = c : Quaternion ℝ → Quaternion ℝ → Quaternion ℝ → Prop) :=
  (Mirror.rightZeropotent (conj _) LeftDivision.quaternion).not.mpr
    binary.quaternion.right_div.left_zeropotent

theorem left_unar :
    ¬ Partial.LeftUnar (fun a b c => a ≠ 0 ∧ a⁻¹ * b = c : Quaternion ℝ → Quaternion ℝ → Quaternion ℝ → Prop) :=
  (Mirror.leftUnar (conj _) LeftDivision.quaternion).not.mpr
    binary.quaternion.right_div.right_unar

theorem right_unar :
    ¬ Partial.RightUnar (fun a b c => a ≠ 0 ∧ a⁻¹ * b = c : Quaternion ℝ → Quaternion ℝ → Quaternion ℝ → Prop) :=
  (Mirror.rightUnar (conj _) LeftDivision.quaternion).not.mpr
    binary.quaternion.right_div.left_unar

theorem left_zero :
    ¬ Partial.LeftZero (fun a b c => a ≠ 0 ∧ a⁻¹ * b = c : Quaternion ℝ → Quaternion ℝ → Quaternion ℝ → Prop) :=
  (Mirror.leftZero (conj _) LeftDivision.quaternion).not.mpr
    binary.quaternion.right_div.right_zero

theorem right_zero :
    ¬ Partial.RightZero (fun a b c => a ≠ 0 ∧ a⁻¹ * b = c : Quaternion ℝ → Quaternion ℝ → Quaternion ℝ → Prop) :=
  (Mirror.rightZero (conj _) LeftDivision.quaternion).not.mpr
    binary.quaternion.right_div.left_zero

theorem left_autodistributive :
    ¬ Partial.LeftAutodistributive (fun a b c => a ≠ 0 ∧ a⁻¹ * b = c : Quaternion ℝ → Quaternion ℝ → Quaternion ℝ → Prop) :=
  (Mirror.leftAutodistributive (conj _) LeftDivision.quaternion).not.mpr
    binary.quaternion.right_div.right_autodistributive

theorem right_autodistributive :
    ¬ Partial.RightAutodistributive (fun a b c => a ≠ 0 ∧ a⁻¹ * b = c : Quaternion ℝ → Quaternion ℝ → Quaternion ℝ → Prop) :=
  (Mirror.rightAutodistributive (conj _) LeftDivision.quaternion).not.mpr
    binary.quaternion.right_div.left_autodistributive

theorem power_associative :
    ¬ Partial.PowerAssociative (fun a b c => a ≠ 0 ∧ a⁻¹ * b = c : Quaternion ℝ → Quaternion ℝ → Quaternion ℝ → Prop) :=
  not_powerAssociative quaternion_reals

theorem moufang :
    ¬ Partial.Moufang (fun a b c => a ≠ 0 ∧ a⁻¹ * b = c : Quaternion ℝ → Quaternion ℝ → Quaternion ℝ → Prop) :=
  not_moufang quaternion_reals

theorem left_alternative :
    ¬ Partial.LeftAlternative (fun a b c => a ≠ 0 ∧ a⁻¹ * b = c : Quaternion ℝ → Quaternion ℝ → Quaternion ℝ → Prop) :=
  (Mirror.leftAlternative (conj _) LeftDivision.quaternion).not.mpr
    binary.quaternion.right_div.right_alternative

theorem right_alternative :
    ¬ Partial.RightAlternative (fun a b c => a ≠ 0 ∧ a⁻¹ * b = c : Quaternion ℝ → Quaternion ℝ → Quaternion ℝ → Prop) :=
  (Mirror.rightAlternative (conj _) LeftDivision.quaternion).not.mpr
    binary.quaternion.right_div.left_alternative

theorem left_semimedial :
    Partial.LeftSemimedial (fun a b c => a ≠ 0 ∧ a⁻¹ * b = c : Quaternion ℝ → Quaternion ℝ → Quaternion ℝ → Prop) :=
  (Mirror.leftSemimedial (conj _) LeftDivision.quaternion).mpr
    binary.quaternion.right_div.right_semimedial

theorem right_semimedial :
    ¬ Partial.RightSemimedial (fun a b c => a ≠ 0 ∧ a⁻¹ * b = c : Quaternion ℝ → Quaternion ℝ → Quaternion ℝ → Prop) :=
  (Mirror.rightSemimedial (conj _) LeftDivision.quaternion).not.mpr
    binary.quaternion.right_div.left_semimedial

theorem medial :
    ¬ Partial.Medial (fun a b c => a ≠ 0 ∧ a⁻¹ * b = c : Quaternion ℝ → Quaternion ℝ → Quaternion ℝ → Prop) :=
  (Mirror.medial (conj _) LeftDivision.quaternion).not.mpr
    binary.quaternion.right_div.medial

theorem jordan_identity :
    ¬ Partial.JordanIdentity (fun a b c => a ≠ 0 ∧ a⁻¹ * b = c : Quaternion ℝ → Quaternion ℝ → Quaternion ℝ → Prop) :=
  not_jordanIdentity quaternion_reals

theorem central :
    ¬ Partial.Central (fun a b c => a ≠ 0 ∧ a⁻¹ * b = c : Quaternion ℝ → Quaternion ℝ → Quaternion ℝ → Prop) :=
  (Mirror.central (conj _) LeftDivision.quaternion).not.mpr
    binary.quaternion.right_div.central

theorem left_divisible :
    ¬ Partial.LeftDivisible (fun a b c => a ≠ 0 ∧ a⁻¹ * b = c : Quaternion ℝ → Quaternion ℝ → Quaternion ℝ → Prop) :=
  (Mirror.leftDivisible (conj _) LeftDivision.quaternion).not.mpr
    binary.quaternion.right_div.right_divisible

theorem left_divisible_except :
    Partial.Except.LeftDivisible (fun a b c => a ≠ 0 ∧ a⁻¹ * b = c : Quaternion ℝ → Quaternion ℝ → Quaternion ℝ → Prop) 0 :=
  ExceptZero.under_leftDivisible ExceptZero.ofField

theorem right_divisible :
    ¬ Partial.RightDivisible (fun a b c => a ≠ 0 ∧ a⁻¹ * b = c : Quaternion ℝ → Quaternion ℝ → Quaternion ℝ → Prop) :=
  (Mirror.rightDivisible (conj _) LeftDivision.quaternion).not.mpr
    binary.quaternion.right_div.left_divisible

theorem right_divisible_except :
    Partial.Except.RightDivisible (fun a b c => a ≠ 0 ∧ a⁻¹ * b = c : Quaternion ℝ → Quaternion ℝ → Quaternion ℝ → Prop) 0 :=
  ExceptZero.under_rightDivisible ExceptZero.ofField

theorem left_involutory :
    ¬ Partial.LeftInvolutory (fun a b c => a ≠ 0 ∧ a⁻¹ * b = c : Quaternion ℝ → Quaternion ℝ → Quaternion ℝ → Prop) :=
  Repeats.not_closed closed

theorem torsion_free :
    ¬ Partial.TorsionFree (fun a b c => a ≠ 0 ∧ a⁻¹ * b = c : Quaternion ℝ → Quaternion ℝ → Quaternion ℝ → Prop) :=
  Repeats.not_unital well_defined unital

theorem diassociative :
    ¬ Partial.Diassociative (fun a b c => a ≠ 0 ∧ a⁻¹ * b = c : Quaternion ℝ → Quaternion ℝ → Quaternion ℝ → Prop) :=
  Repeats.not_flexible flexible

theorem functionally_complete :
    ¬ Partial.FunctionallyComplete (fun a b c => a ≠ 0 ∧ a⁻¹ * b = c : Quaternion ℝ → Quaternion ℝ → Quaternion ℝ → Prop) :=
  Repeats.not_complete_of (z := 0) (b := 1) (fun _ h => absurd rfl h.1) one_ne_zero

theorem semisymmetric :
    ¬ Partial.Semisymmetric (fun a b c => a ≠ 0 ∧ a⁻¹ * b = c : Quaternion ℝ → Quaternion ℝ → Quaternion ℝ → Prop) :=
  Partial.not_semisymmetric_of closed

theorem inverse_property :
    ¬ Partial.InverseProperty (fun a b c => a ≠ 0 ∧ a⁻¹ * b = c : Quaternion ℝ → Quaternion ℝ → Quaternion ℝ → Prop) :=
  Partial.not_inverseProperty_of closed

theorem nilpotent :
    ¬ Partial.Nilpotent (fun a b c => a ≠ 0 ∧ a⁻¹ * b = c : Quaternion ℝ → Quaternion ℝ → Quaternion ℝ → Prop) :=
  Partial.not_nilpotent_of closed

theorem solvable :
    ¬ Partial.Solvable (fun a b c => a ≠ 0 ∧ a⁻¹ * b = c : Quaternion ℝ → Quaternion ℝ → Quaternion ℝ → Prop) :=
  Partial.not_solvable_of closed

theorem simple :
    ¬ Partial.Simple (fun a b c => a ≠ 0 ∧ a⁻¹ * b = c : Quaternion ℝ → Quaternion ℝ → Quaternion ℝ → Prop) :=
  Partial.not_simple_of closed

theorem left_regular :
    ¬ Partial.LeftRegular (fun a b c => a ≠ 0 ∧ a⁻¹ * b = c : Quaternion ℝ → Quaternion ℝ → Quaternion ℝ → Prop) :=
  LeftRegular.not_of well_defined (a := 2) (b := 4) (v := 2) (by norm_num) (by norm_num)

theorem radicable :
    ¬ Partial.Radicable (fun a b c => a ≠ 0 ∧ a⁻¹ * b = c : Quaternion ℝ → Quaternion ℝ → Quaternion ℝ → Prop) :=
  Radicable.Parts.not_square (a := 0) fun x ⟨b, e⟩ => b (by simpa using e)

private def turned (a : Quaternion ℝ) : Quaternion ℝ := ⟨a.re, -a.imI, -a.imJ, a.imK⟩
private theorem back (a : Quaternion ℝ) : turned (turned a) = a := by ext <;> simp [turned]
private theorem turned_mul (a b : Quaternion ℝ) : turned (a * b) = turned a * turned b := by ext <;> simp [turned] <;> ring
private theorem turned_ne {a : Quaternion ℝ} (h : a ≠ 0) : turned a ≠ 0 := fun e => h (by rw [← back a, e]; ext <;> simp [turned])
private theorem turned_inv {a : Quaternion ℝ} (h : a ≠ 0) : turned a⁻¹ = (turned a)⁻¹ := by
  refine eq_inv_of_mul_eq_one_left ?_
  rw [← turned_mul, inv_mul_cancel₀ h]; ext <;> simp [turned]
private theorem moves : turned ⟨0, 1, 0, 0⟩ ≠ ⟨0, 1, 0, 0⟩ := fun h => by
  have h : (-1 : ℝ) = 1 := congrArg (·.imI) h
  norm_num at h

theorem rigid :
    ¬ Partial.Rigid (fun a b c => a ≠ 0 ∧ a⁻¹ * b = c : Quaternion ℝ → Quaternion ℝ → Quaternion ℝ → Prop) :=
  Symmetries.not_rigid_part turned back (fun a b v ⟨n, e⟩ => ⟨turned_ne n, by rw [← e, turned_mul, turned_inv n]⟩) moves

end binary.quaternion.left_div
