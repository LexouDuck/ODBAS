import Mathlib.NumberTheory.Padics.PadicNumbers
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Odbas.Division
import Odbas.ExceptZero
import Odbas.LeftRegular
import Odbas.Radicable
import Odbas.Repeats
import Odbas.Symmetries

/-! (ℚₚ, ÷) -/

namespace binary.padic_rat.div
open Odbas
variable (p : ℕ) [Fact p.Prime]
set_option linter.unusedSectionVars false

theorem closed :
    ¬ Partial.Closed (fun a b c => b ≠ 0 ∧ a / b = c : Padic p → Padic p → Padic p → Prop) :=
  Partial.not_closed Division.no

theorem closed_except :
    ∀ (p : ℕ) [Fact p.Prime], Partial.Except.Closed (fun a b c => b ≠ 0 ∧ a / b = c : Padic p → Padic p → Padic p → Prop) 0 :=
  fun _ _ => by
  rw [ExceptZero.div_eq_over]; exact ExceptZero.over_closed

theorem unital :
    ¬ Partial.Unital (fun a b c => b ≠ 0 ∧ a / b = c : Padic p → Padic p → Padic p → Prop) :=
  Partial.unital_of_no_neutral (Partial.no_neutral Division.no)

theorem left_unital :
    ¬ Partial.LeftUnital (fun a b c => b ≠ 0 ∧ a / b = c : Padic p → Padic p → Padic p → Prop) :=
  Partial.not_leftUnital Division.no

theorem right_unital :
    Partial.RightUnital (fun a b c => b ≠ 0 ∧ a / b = c : Padic p → Padic p → Padic p → Prop) :=
  Division.rightUnital

theorem inversible :
    ¬ Partial.Inversible (fun a b c => b ≠ 0 ∧ a / b = c : Padic p → Padic p → Padic p → Prop) :=
  Partial.inversible_of_no_neutral (Partial.no_neutral Division.no)

theorem left_inversible :
    ¬ Partial.LeftInversible (fun a b c => b ≠ 0 ∧ a / b = c : Padic p → Padic p → Padic p → Prop) :=
  Partial.leftInversible_of_no_neutral (Partial.no_neutral Division.no)

theorem right_inversible :
    ¬ Partial.RightInversible (fun a b c => b ≠ 0 ∧ a / b = c : Padic p → Padic p → Padic p → Prop) :=
  Partial.rightInversible_of_no_neutral (Partial.no_neutral Division.no)

theorem weakly_inversible :
    ¬ Partial.WeaklyInversible (fun a b c => b ≠ 0 ∧ a / b = c : Padic p → Padic p → Padic p → Prop) :=
  Partial.not_weaklyInversible Division.no

theorem weakly_inversible_except :
    ∀ (p : ℕ) [Fact p.Prime], Partial.Except.WeaklyInversible (fun a b c => b ≠ 0 ∧ a / b = c : Padic p → Padic p → Padic p → Prop) 0 :=
  fun _ _ => by
  rw [ExceptZero.div_eq_over]; exact ExceptZero.over_weaklyInversible one_ne_zero (fun _ => mul_inv_cancel₀)

theorem regular :
    ¬ Partial.Regular (fun a b c => b ≠ 0 ∧ a / b = c : Padic p → Padic p → Padic p → Prop) :=
  Partial.not_regular Division.no

theorem regular_except :
    ∀ (p : ℕ) [Fact p.Prime], Partial.Except.Regular (fun a b c => b ≠ 0 ∧ a / b = c : Padic p → Padic p → Padic p → Prop) 0 :=
  fun _ _ => by
  rw [ExceptZero.div_eq_over]; exact ExceptZero.over_regular ExceptZero.ofField

theorem uniquely_regular :
    ¬ Partial.UniquelyRegular (fun a b c => b ≠ 0 ∧ a / b = c : Padic p → Padic p → Padic p → Prop) :=
  Partial.not_uniquelyRegular Division.no

theorem uniquely_regular_except :
    ∀ (p : ℕ) [Fact p.Prime], Partial.Except.UniquelyRegular (fun a b c => b ≠ 0 ∧ a / b = c : Padic p → Padic p → Padic p → Prop) 0 :=
  fun _ _ => by
  rw [ExceptZero.div_eq_over]; exact ExceptZero.over_uniquelyRegular ExceptZero.ofField

theorem left_cancellative :
    ¬ Partial.LeftCancellative (fun a b c => b ≠ 0 ∧ a / b = c : Padic p → Padic p → Padic p → Prop) :=
  Division.not_leftCancellative

theorem left_cancellative_except :
    ∀ (p : ℕ) [Fact p.Prime], Partial.Except.LeftCancellative (fun a b c => b ≠ 0 ∧ a / b = c : Padic p → Padic p → Padic p → Prop) 0 :=
  fun _ _ => by
  rw [ExceptZero.div_eq_over]; exact ExceptZero.over_leftCancellative ExceptZero.ofField

theorem right_cancellative :
    Partial.RightCancellative (fun a b c => b ≠ 0 ∧ a / b = c : Padic p → Padic p → Padic p → Prop) :=
  Division.rightCancellative

theorem associative :
    ¬ Partial.Associative (fun a b c => b ≠ 0 ∧ a / b = c : Padic p → Padic p → Padic p → Prop) :=
  Division.not_associative

theorem flexible :
    ¬ Partial.Flexible (fun a b c => b ≠ 0 ∧ a / b = c : Padic p → Padic p → Padic p → Prop) :=
  Division.not_flexible

theorem commutative :
    ¬ Partial.Commutative (fun a b c => b ≠ 0 ∧ a / b = c : Padic p → Padic p → Padic p → Prop) :=
  Partial.not_commutative Division.no (Division.at_one 0)

theorem centerless :
    ¬ Partial.Centerless (fun a b c => b ≠ 0 ∧ a / b = c : Padic p → Padic p → Padic p → Prop) :=
  Partial.centerless_of_no_neutral (Partial.no_neutral Division.no)

theorem anticommutative :
    ¬ Partial.Anticommutative (fun a b c => b ≠ 0 ∧ a / b = c : Padic p → Padic p → Padic p → Prop) :=
  Partial.anticommutative_of_no_neutral (Partial.no_neutral Division.no)

theorem left_anticommutative :
    ¬ Partial.LeftAnticommutative (fun a b c => b ≠ 0 ∧ a / b = c : Padic p → Padic p → Padic p → Prop) :=
  Partial.leftAnticommutative_of_no_neutral (Partial.no_neutral Division.no)

theorem right_anticommutative :
    ¬ Partial.RightAnticommutative (fun a b c => b ≠ 0 ∧ a / b = c : Padic p → Padic p → Padic p → Prop) :=
  Partial.rightAnticommutative_of_no_neutral (Partial.no_neutral Division.no)

theorem absorbant :
    ¬ Partial.Absorbant (fun a b c => b ≠ 0 ∧ a / b = c : Padic p → Padic p → Padic p → Prop) :=
  Partial.not_absorbant Division.no

theorem left_absorbant :
    ¬ Partial.LeftAbsorbant (fun a b c => b ≠ 0 ∧ a / b = c : Padic p → Padic p → Padic p → Prop) :=
  Partial.not_leftAbsorbant Division.no

theorem left_absorbant_where_defined :
    ∀ (p : ℕ) [Fact p.Prime], Partial.WhereDefined.LeftAbsorbant (fun a b c => b ≠ 0 ∧ a / b = c : Padic p → Padic p → Padic p → Prop) :=
  fun _ _ => by
  rw [ExceptZero.div_eq_over]; exact ExceptZero.over_leftAbsorbant one_ne_zero

theorem right_absorbant :
    ¬ Partial.RightAbsorbant (fun a b c => b ≠ 0 ∧ a / b = c : Padic p → Padic p → Padic p → Prop) :=
  Division.not_rightAbsorbant

theorem idempotent :
    ¬ Partial.Idempotent (fun a b c => b ≠ 0 ∧ a / b = c : Padic p → Padic p → Padic p → Prop) :=
  Partial.not_idempotent Division.no

theorem conservative :
    ¬ Partial.Conservative (fun a b c => b ≠ 0 ∧ a / b = c : Padic p → Padic p → Padic p → Prop) :=
  Partial.not_conservative Division.no

theorem unipotent :
    ¬ Partial.Unipotent (fun a b c => b ≠ 0 ∧ a / b = c : Padic p → Padic p → Padic p → Prop) :=
  Partial.not_unipotent Division.no (Division.at_one 1)

theorem unipotent_where_defined :
    ∀ (p : ℕ) [Fact p.Prime], Partial.WhereDefined.Unipotent (fun a b c => b ≠ 0 ∧ a / b = c : Padic p → Padic p → Padic p → Prop) :=
  fun _ _ => by
  rw [ExceptZero.div_eq_over]; exact ExceptZero.over_unipotent (fun _ => mul_inv_cancel₀)

theorem periodic :
    ¬ Partial.Periodic (fun a b c => b ≠ 0 ∧ a / b = c : Padic p → Padic p → Padic p → Prop) :=
  Partial.periodic_of_no_neutral (Partial.no_neutral Division.no)

theorem left_zeropotent :
    ¬ Partial.LeftZeropotent (fun a b c => b ≠ 0 ∧ a / b = c : Padic p → Padic p → Padic p → Prop) :=
  Division.not_leftZeropotent

theorem right_zeropotent :
    ¬ Partial.RightZeropotent (fun a b c => b ≠ 0 ∧ a / b = c : Padic p → Padic p → Padic p → Prop) :=
  Partial.not_rightZeropotent Division.no (Division.at_one 1)

theorem well_defined :
    Partial.WellDefined (fun a b c => b ≠ 0 ∧ a / b = c : Padic p → Padic p → Padic p → Prop) :=
  Division.wellDefined

theorem left_unar :
    ¬ Partial.LeftUnar (fun a b c => b ≠ 0 ∧ a / b = c : Padic p → Padic p → Padic p → Prop) :=
  Partial.not_leftUnar Division.no (Division.at_one 1)

theorem right_unar :
    ¬ Partial.RightUnar (fun a b c => b ≠ 0 ∧ a / b = c : Padic p → Padic p → Padic p → Prop) :=
  Division.not_rightUnar

theorem left_zero :
    ¬ Partial.LeftZero (fun a b c => b ≠ 0 ∧ a / b = c : Padic p → Padic p → Padic p → Prop) :=
  Partial.not_leftZero Division.no

theorem right_zero :
    ¬ Partial.RightZero (fun a b c => b ≠ 0 ∧ a / b = c : Padic p → Padic p → Padic p → Prop) :=
  Partial.not_rightZero Division.no

theorem left_autodistributive :
    ¬ Partial.LeftAutodistributive (fun a b c => b ≠ 0 ∧ a / b = c : Padic p → Padic p → Padic p → Prop) :=
  Division.not_leftAutodistributive

theorem right_autodistributive :
    ¬ Partial.RightAutodistributive (fun a b c => b ≠ 0 ∧ a / b = c : Padic p → Padic p → Padic p → Prop) :=
  Division.not_rightAutodistributive

theorem power_associative :
    ¬ Partial.PowerAssociative (fun a b c => b ≠ 0 ∧ a / b = c : Padic p → Padic p → Padic p → Prop) :=
  Division.not_powerAssociative

theorem moufang :
    ¬ Partial.Moufang (fun a b c => b ≠ 0 ∧ a / b = c : Padic p → Padic p → Padic p → Prop) :=
  Division.not_moufang

theorem left_alternative :
    ¬ Partial.LeftAlternative (fun a b c => b ≠ 0 ∧ a / b = c : Padic p → Padic p → Padic p → Prop) :=
  Division.not_leftAlternative

theorem right_alternative :
    ¬ Partial.RightAlternative (fun a b c => b ≠ 0 ∧ a / b = c : Padic p → Padic p → Padic p → Prop) :=
  Division.not_rightAlternative

theorem left_semimedial :
    Partial.LeftSemimedial (fun a b c => b ≠ 0 ∧ a / b = c : Padic p → Padic p → Padic p → Prop) :=
  Division.leftSemimedial

theorem right_semimedial :
    Partial.RightSemimedial (fun a b c => b ≠ 0 ∧ a / b = c : Padic p → Padic p → Padic p → Prop) :=
  Division.rightSemimedial

theorem medial :
    Partial.Medial (fun a b c => b ≠ 0 ∧ a / b = c : Padic p → Padic p → Padic p → Prop) :=
  Division.medial

theorem jordan_identity :
    Partial.JordanIdentity (fun a b c => b ≠ 0 ∧ a / b = c : Padic p → Padic p → Padic p → Prop) :=
  Division.jordanIdentity

theorem central :
    ¬ Partial.Central (fun a b c => b ≠ 0 ∧ a / b = c : Padic p → Padic p → Padic p → Prop) :=
  Partial.not_central Division.no

theorem left_divisible :
    ¬ Partial.LeftDivisible (fun a b c => b ≠ 0 ∧ a / b = c : Padic p → Padic p → Padic p → Prop) :=
  Partial.not_leftDivisible Division.no

theorem left_divisible_except :
    ∀ (p : ℕ) [Fact p.Prime], Partial.Except.LeftDivisible (fun a b c => b ≠ 0 ∧ a / b = c : Padic p → Padic p → Padic p → Prop) 0 :=
  fun _ _ => by
  rw [ExceptZero.div_eq_over]; exact ExceptZero.over_leftDivisible ExceptZero.ofField

theorem right_divisible :
    ¬ Partial.RightDivisible (fun a b c => b ≠ 0 ∧ a / b = c : Padic p → Padic p → Padic p → Prop) :=
  Division.not_rightDivisible

theorem right_divisible_except :
    ∀ (p : ℕ) [Fact p.Prime], Partial.Except.RightDivisible (fun a b c => b ≠ 0 ∧ a / b = c : Padic p → Padic p → Padic p → Prop) 0 :=
  fun _ _ => by
  rw [ExceptZero.div_eq_over]; exact ExceptZero.over_rightDivisible ExceptZero.ofField

theorem left_involutory :
    ∀ (p : ℕ) [Fact p.Prime], ¬ Partial.LeftInvolutory (fun a b c => b ≠ 0 ∧ a / b = c : Padic p → Padic p → Padic p → Prop) :=
  fun p _ => Repeats.not_closed (closed p)

theorem left_involutory_where_defined :
    ∀ (p : ℕ) [Fact p.Prime], Partial.WhereDefined.LeftInvolutory (fun a b c => b ≠ 0 ∧ a / b = c : Padic p → Padic p → Padic p → Prop) :=
  fun p _ a b x v ⟨b0, e⟩ ⟨x0, i⟩ => by
    subst e; rw [← i, div_div_cancel₀]
    rintro rfl; exact x0 (zero_div b)

theorem torsion_free :
    ∀ (p : ℕ) [Fact p.Prime], ¬ Partial.TorsionFree (fun a b c => b ≠ 0 ∧ a / b = c : Padic p → Padic p → Padic p → Prop) :=
  fun p _ => Repeats.not_unital (well_defined p) (unital p)

theorem diassociative :
    ∀ (p : ℕ) [Fact p.Prime], ¬ Partial.Diassociative (fun a b c => b ≠ 0 ∧ a / b = c : Padic p → Padic p → Padic p → Prop) :=
  fun p _ => Repeats.not_flexible (flexible p)

theorem functionally_complete :
    ∀ (p : ℕ) [Fact p.Prime], ¬ Partial.FunctionallyComplete (fun a b c => b ≠ 0 ∧ a / b = c : Padic p → Padic p → Padic p → Prop) :=
  fun p _ => Repeats.not_complete_of (z := 0) (b := 1) (fun _ h => absurd rfl h.1) one_ne_zero

theorem semisymmetric :
    ∀ (p : ℕ) [Fact p.Prime], ¬ Partial.Semisymmetric (fun a b c => b ≠ 0 ∧ a / b = c : Padic p → Padic p → Padic p → Prop) :=
  fun p _ => Partial.not_semisymmetric_of (closed p)

theorem inverse_property :
    ∀ (p : ℕ) [Fact p.Prime], ¬ Partial.InverseProperty (fun a b c => b ≠ 0 ∧ a / b = c : Padic p → Padic p → Padic p → Prop) :=
  fun p _ => Partial.not_inverseProperty_of (closed p)

theorem nilpotent :
    ∀ (p : ℕ) [Fact p.Prime], ¬ Partial.Nilpotent (fun a b c => b ≠ 0 ∧ a / b = c : Padic p → Padic p → Padic p → Prop) :=
  fun p _ => Partial.not_nilpotent_of (closed p)

theorem solvable :
    ∀ (p : ℕ) [Fact p.Prime], ¬ Partial.Solvable (fun a b c => b ≠ 0 ∧ a / b = c : Padic p → Padic p → Padic p → Prop) :=
  fun p _ => Partial.not_solvable_of (closed p)

theorem simple :
    ∀ (p : ℕ) [Fact p.Prime], ¬ Partial.Simple (fun a b c => b ≠ 0 ∧ a / b = c : Padic p → Padic p → Padic p → Prop) :=
  fun p _ => Partial.not_simple_of (closed p)

theorem left_regular :
    ∀ (p : ℕ) [Fact p.Prime], ¬ Partial.LeftRegular (fun a b c => b ≠ 0 ∧ a / b = c : Padic p → Padic p → Padic p → Prop) :=
  fun p _ => LeftRegular.not_of_unital (well_defined p) (right_unital p) (idempotent p)

theorem radicable :
    ∀ (p : ℕ) [Fact p.Prime], ¬ Partial.Radicable (fun a b c => b ≠ 0 ∧ a / b = c : Padic p → Padic p → Padic p → Prop) :=
  fun p _ => Radicable.Parts.not_square (a := 0) fun x ⟨b, e⟩ => b (by simpa using e)

theorem rigid :
    ∀ (p : ℕ) [Fact p.Prime], ¬ Partial.Rigid (fun a b c => b ≠ 0 ∧ a / b = c : Padic p → Padic p → Padic p → Prop) :=
  fun p _ => Symmetries.not_rigid_part (·⁻¹) inv_inv (fun a b v ⟨n, e⟩ => ⟨inv_ne_zero n, by rw [← e, inv_div_inv, inv_div]⟩) (a := 2) fun h => by
    have h := congrArg (· * (2 : ℚ_[p])) h
    have h : (1 : ℚ_[p]) = 2 * 2 := (inv_mul_cancel₀ two_ne_zero).symm.trans h
    have h : ((1 : ℕ) : ℚ_[p]) = ((4 : ℕ) : ℚ_[p]) := by push_cast; rw [h]; norm_num
    exact absurd (Nat.cast_injective h) (by decide)

end binary.padic_rat.div
