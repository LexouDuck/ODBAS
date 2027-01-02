import Odbas.LeftRegular
import Odbas.NearMisses
import Odbas.Powers
import Odbas.Radicable
import Odbas.Repeats
import Odbas.Tetration
import Proofs.binary.nat.tetration

/-! (ℚ, ↑↑) -/

namespace binary.rat.tetration
open Odbas

private theorem p : Tetration.Powers (fun a b c => Odbas.Powers.Defined a b ∧ (a : ℝ) ^ (b : ℝ) = c : ℚ → ℚ → ℚ → Prop) where
  same m n c := by
    have e : (((m : ℕ) : ℚ) : ℝ) ^ (((n : ℕ) : ℚ) : ℝ) = ((m ^ n : ℕ) : ℝ) := by
      push_cast; exact Real.rpow_natCast _ _
    constructor
    · rintro ⟨_, h⟩; exact_mod_cast h.symm.trans e
    · rintro rfl
      exact ⟨by push_cast; exact Powers.defined_nat m n, e.trans (by push_cast; rfl)⟩
  func h k := by exact_mod_cast h.2.symm.trans k.2
  one a := ⟨by
    rcases eq_or_ne a 0 with rfl | h
    · exact .inr (.inl ⟨by simp, by simp⟩)
    · exact .inr (.inr ⟨by exact_mod_cast h, 1, by simp⟩), by simp⟩
  one_left {b c} h := by
    have := h.2; rw [Rat.cast_one, Real.one_rpow] at this; exact_mod_cast this.symm
  zero {a c} h := by
    have := h.2; rw [Rat.cast_zero, Real.rpow_zero] at this; exact_mod_cast this.symm

theorem left_cancellative :
    ¬ Partial.LeftCancellative (Odbas.Tetration.Tetration (fun a b c => Odbas.Powers.Defined a b ∧ (a : ℝ) ^ (b : ℝ) = c) : ℚ → ℚ → ℚ → Prop) :=
  Part.leftCancellative_among p.part binary.nat.tetration.left_cancellative

theorem right_cancellative :
    ¬ Partial.RightCancellative (Odbas.Tetration.Tetration (fun a b c => Odbas.Powers.Defined a b ∧ (a : ℝ) ^ (b : ℝ) = c) : ℚ → ℚ → ℚ → Prop) :=
  Part.rightCancellative_among p.part binary.nat.tetration.right_cancellative

theorem associative :
    ¬ Partial.Associative (Odbas.Tetration.Tetration (fun a b c => Odbas.Powers.Defined a b ∧ (a : ℝ) ^ (b : ℝ) = c) : ℚ → ℚ → ℚ → Prop) :=
  Part.associative_among p.part binary.nat.tetration.associative

theorem flexible :
    ¬ Partial.Flexible (Odbas.Tetration.Tetration (fun a b c => Odbas.Powers.Defined a b ∧ (a : ℝ) ^ (b : ℝ) = c) : ℚ → ℚ → ℚ → Prop) :=
  Part.flexible_among p.part binary.nat.tetration.flexible

theorem commutative :
    ¬ Partial.Commutative (Odbas.Tetration.Tetration (fun a b c => Odbas.Powers.Defined a b ∧ (a : ℝ) ^ (b : ℝ) = c) : ℚ → ℚ → ℚ → Prop) :=
  Part.commutative_among p.part binary.nat.tetration.commutative

theorem idempotent :
    ¬ Partial.Idempotent (Odbas.Tetration.Tetration (fun a b c => Odbas.Powers.Defined a b ∧ (a : ℝ) ^ (b : ℝ) = c) : ℚ → ℚ → ℚ → Prop) :=
  Part.idempotent_among p.part binary.nat.tetration.idempotent

theorem conservative :
    ¬ Partial.Conservative (Odbas.Tetration.Tetration (fun a b c => Odbas.Powers.Defined a b ∧ (a : ℝ) ^ (b : ℝ) = c) : ℚ → ℚ → ℚ → Prop) :=
  Part.conservative_among p.part binary.nat.tetration.conservative

theorem unipotent :
    ¬ Partial.Unipotent (Odbas.Tetration.Tetration (fun a b c => Odbas.Powers.Defined a b ∧ (a : ℝ) ^ (b : ℝ) = c) : ℚ → ℚ → ℚ → Prop) :=
  Part.unipotent_among p.part binary.nat.tetration.unipotent

theorem left_zeropotent :
    ¬ Partial.LeftZeropotent (Odbas.Tetration.Tetration (fun a b c => Odbas.Powers.Defined a b ∧ (a : ℝ) ^ (b : ℝ) = c) : ℚ → ℚ → ℚ → Prop) :=
  Part.leftZeropotent_among p.part binary.nat.tetration.left_zeropotent

theorem right_zeropotent :
    ¬ Partial.RightZeropotent (Odbas.Tetration.Tetration (fun a b c => Odbas.Powers.Defined a b ∧ (a : ℝ) ^ (b : ℝ) = c) : ℚ → ℚ → ℚ → Prop) :=
  Part.rightZeropotent_among p.part binary.nat.tetration.right_zeropotent

theorem left_unar :
    ¬ Partial.LeftUnar (Odbas.Tetration.Tetration (fun a b c => Odbas.Powers.Defined a b ∧ (a : ℝ) ^ (b : ℝ) = c) : ℚ → ℚ → ℚ → Prop) :=
  Part.leftUnar_among p.part binary.nat.tetration.left_unar

theorem right_unar :
    ¬ Partial.RightUnar (Odbas.Tetration.Tetration (fun a b c => Odbas.Powers.Defined a b ∧ (a : ℝ) ^ (b : ℝ) = c) : ℚ → ℚ → ℚ → Prop) :=
  Part.rightUnar_among p.part binary.nat.tetration.right_unar

theorem left_zero :
    ¬ Partial.LeftZero (Odbas.Tetration.Tetration (fun a b c => Odbas.Powers.Defined a b ∧ (a : ℝ) ^ (b : ℝ) = c) : ℚ → ℚ → ℚ → Prop) :=
  Part.leftZero_among p.part binary.nat.tetration.left_zero

theorem right_zero :
    ¬ Partial.RightZero (Odbas.Tetration.Tetration (fun a b c => Odbas.Powers.Defined a b ∧ (a : ℝ) ^ (b : ℝ) = c) : ℚ → ℚ → ℚ → Prop) :=
  Part.rightZero_among p.part binary.nat.tetration.right_zero

theorem left_autodistributive :
    ¬ Partial.LeftAutodistributive (Odbas.Tetration.Tetration (fun a b c => Odbas.Powers.Defined a b ∧ (a : ℝ) ^ (b : ℝ) = c) : ℚ → ℚ → ℚ → Prop) :=
  Part.leftAutodistributive_among p.part binary.nat.tetration.left_autodistributive

theorem right_autodistributive :
    ¬ Partial.RightAutodistributive (Odbas.Tetration.Tetration (fun a b c => Odbas.Powers.Defined a b ∧ (a : ℝ) ^ (b : ℝ) = c) : ℚ → ℚ → ℚ → Prop) :=
  Part.rightAutodistributive_among p.part binary.nat.tetration.right_autodistributive

theorem left_alternative :
    ¬ Partial.LeftAlternative (Odbas.Tetration.Tetration (fun a b c => Odbas.Powers.Defined a b ∧ (a : ℝ) ^ (b : ℝ) = c) : ℚ → ℚ → ℚ → Prop) :=
  Part.leftAlternative_among p.part binary.nat.tetration.left_alternative

theorem right_alternative :
    ¬ Partial.RightAlternative (Odbas.Tetration.Tetration (fun a b c => Odbas.Powers.Defined a b ∧ (a : ℝ) ^ (b : ℝ) = c) : ℚ → ℚ → ℚ → Prop) :=
  Part.rightAlternative_among p.part binary.nat.tetration.right_alternative

theorem moufang :
    ¬ Partial.Moufang (Odbas.Tetration.Tetration (fun a b c => Odbas.Powers.Defined a b ∧ (a : ℝ) ^ (b : ℝ) = c) : ℚ → ℚ → ℚ → Prop) :=
  Part.moufang_among p.part binary.nat.tetration.moufang

theorem left_semimedial :
    ¬ Partial.LeftSemimedial (Odbas.Tetration.Tetration (fun a b c => Odbas.Powers.Defined a b ∧ (a : ℝ) ^ (b : ℝ) = c) : ℚ → ℚ → ℚ → Prop) :=
  Part.leftSemimedial_among p.part binary.nat.tetration.left_semimedial

theorem right_semimedial :
    ¬ Partial.RightSemimedial (Odbas.Tetration.Tetration (fun a b c => Odbas.Powers.Defined a b ∧ (a : ℝ) ^ (b : ℝ) = c) : ℚ → ℚ → ℚ → Prop) :=
  Part.rightSemimedial_among p.part binary.nat.tetration.right_semimedial

theorem medial :
    ¬ Partial.Medial (Odbas.Tetration.Tetration (fun a b c => Odbas.Powers.Defined a b ∧ (a : ℝ) ^ (b : ℝ) = c) : ℚ → ℚ → ℚ → Prop) :=
  Part.medial_among p.part binary.nat.tetration.medial

theorem jordan_identity :
    ¬ Partial.JordanIdentity (Odbas.Tetration.Tetration (fun a b c => Odbas.Powers.Defined a b ∧ (a : ℝ) ^ (b : ℝ) = c) : ℚ → ℚ → ℚ → Prop) :=
  Part.jordanIdentity_among p.part binary.nat.tetration.jordan_identity

theorem central :
    ¬ Partial.Central (Odbas.Tetration.Tetration (fun a b c => Odbas.Powers.Defined a b ∧ (a : ℝ) ^ (b : ℝ) = c) : ℚ → ℚ → ℚ → Prop) :=
  Part.central_among p.part binary.nat.tetration.central

theorem power_associative :
    ¬ Partial.PowerAssociative (Odbas.Tetration.Tetration (fun a b c => Odbas.Powers.Defined a b ∧ (a : ℝ) ^ (b : ℝ) = c) : ℚ → ℚ → ℚ → Prop) :=
  Part.powerAssociative_among p.part binary.nat.tetration.power_associative

theorem unital :
    ¬ Partial.Unital (Odbas.Tetration.Tetration (fun a b c => Odbas.Powers.Defined a b ∧ (a : ℝ) ^ (b : ℝ) = c) : ℚ → ℚ → ℚ → Prop) :=
  Partial.unital_of_no_neutral Tetration.Powers.no_neutral

theorem centerless :
    ¬ Partial.Centerless (Odbas.Tetration.Tetration (fun a b c => Odbas.Powers.Defined a b ∧ (a : ℝ) ^ (b : ℝ) = c) : ℚ → ℚ → ℚ → Prop) :=
  Partial.centerless_of_no_neutral Tetration.Powers.no_neutral

theorem inversible :
    ¬ Partial.Inversible (Odbas.Tetration.Tetration (fun a b c => Odbas.Powers.Defined a b ∧ (a : ℝ) ^ (b : ℝ) = c) : ℚ → ℚ → ℚ → Prop) :=
  Partial.inversible_of_no_neutral Tetration.Powers.no_neutral

theorem left_inversible :
    ¬ Partial.LeftInversible (Odbas.Tetration.Tetration (fun a b c => Odbas.Powers.Defined a b ∧ (a : ℝ) ^ (b : ℝ) = c) : ℚ → ℚ → ℚ → Prop) :=
  Partial.leftInversible_of_no_neutral Tetration.Powers.no_neutral

theorem right_inversible :
    ¬ Partial.RightInversible (Odbas.Tetration.Tetration (fun a b c => Odbas.Powers.Defined a b ∧ (a : ℝ) ^ (b : ℝ) = c) : ℚ → ℚ → ℚ → Prop) :=
  Partial.rightInversible_of_no_neutral Tetration.Powers.no_neutral

theorem anticommutative :
    ¬ Partial.Anticommutative (Odbas.Tetration.Tetration (fun a b c => Odbas.Powers.Defined a b ∧ (a : ℝ) ^ (b : ℝ) = c) : ℚ → ℚ → ℚ → Prop) :=
  Partial.anticommutative_of_no_neutral Tetration.Powers.no_neutral

theorem left_anticommutative :
    ¬ Partial.LeftAnticommutative (Odbas.Tetration.Tetration (fun a b c => Odbas.Powers.Defined a b ∧ (a : ℝ) ^ (b : ℝ) = c) : ℚ → ℚ → ℚ → Prop) :=
  Partial.leftAnticommutative_of_no_neutral Tetration.Powers.no_neutral

theorem right_anticommutative :
    ¬ Partial.RightAnticommutative (Odbas.Tetration.Tetration (fun a b c => Odbas.Powers.Defined a b ∧ (a : ℝ) ^ (b : ℝ) = c) : ℚ → ℚ → ℚ → Prop) :=
  Partial.rightAnticommutative_of_no_neutral Tetration.Powers.no_neutral

theorem periodic :
    ¬ Partial.Periodic (Odbas.Tetration.Tetration (fun a b c => Odbas.Powers.Defined a b ∧ (a : ℝ) ^ (b : ℝ) = c) : ℚ → ℚ → ℚ → Prop) :=
  Partial.periodic_of_no_neutral Tetration.Powers.no_neutral

theorem closed :
    ¬ Partial.Closed (Odbas.Tetration.Tetration (fun a b c => Odbas.Powers.Defined a b ∧ (a : ℝ) ^ (b : ℝ) = c) : ℚ → ℚ → ℚ → Prop) :=
  Partial.not_closed Tetration.Powers.no

theorem left_unital :
    ¬ Partial.LeftUnital (Odbas.Tetration.Tetration (fun a b c => Odbas.Powers.Defined a b ∧ (a : ℝ) ^ (b : ℝ) = c) : ℚ → ℚ → ℚ → Prop) :=
  Tetration.Powers.not_leftUnital

theorem weakly_inversible :
    ¬ Partial.WeaklyInversible (Odbas.Tetration.Tetration (fun a b c => Odbas.Powers.Defined a b ∧ (a : ℝ) ^ (b : ℝ) = c) : ℚ → ℚ → ℚ → Prop) :=
  p.not_weaklyInversible

theorem regular :
    ¬ Partial.Regular (Odbas.Tetration.Tetration (fun a b c => Odbas.Powers.Defined a b ∧ (a : ℝ) ^ (b : ℝ) = c) : ℚ → ℚ → ℚ → Prop) :=
  Tetration.Powers.not_regular

theorem uniquely_regular :
    ¬ Partial.UniquelyRegular (Odbas.Tetration.Tetration (fun a b c => Odbas.Powers.Defined a b ∧ (a : ℝ) ^ (b : ℝ) = c) : ℚ → ℚ → ℚ → Prop) :=
  Tetration.Powers.not_uniquelyRegular

theorem absorbant :
    ¬ Partial.Absorbant (Odbas.Tetration.Tetration (fun a b c => Odbas.Powers.Defined a b ∧ (a : ℝ) ^ (b : ℝ) = c) : ℚ → ℚ → ℚ → Prop) :=
  p.not_absorbant

theorem right_absorbant :
    ¬ Partial.RightAbsorbant (Odbas.Tetration.Tetration (fun a b c => Odbas.Powers.Defined a b ∧ (a : ℝ) ^ (b : ℝ) = c) : ℚ → ℚ → ℚ → Prop) :=
  p.not_rightAbsorbant

theorem left_divisible :
    ¬ Partial.LeftDivisible (Odbas.Tetration.Tetration (fun a b c => Odbas.Powers.Defined a b ∧ (a : ℝ) ^ (b : ℝ) = c) : ℚ → ℚ → ℚ → Prop) :=
  Tetration.Powers.not_leftDivisible

theorem right_divisible :
    ¬ Partial.RightDivisible (Odbas.Tetration.Tetration (fun a b c => Odbas.Powers.Defined a b ∧ (a : ℝ) ^ (b : ℝ) = c) : ℚ → ℚ → ℚ → Prop) :=
  p.not_rightDivisible

theorem left_absorbant :
    ¬ Partial.LeftAbsorbant (Odbas.Tetration.Tetration (fun a b c => Odbas.Powers.Defined a b ∧ (a : ℝ) ^ (b : ℝ) = c) : ℚ → ℚ → ℚ → Prop) :=
  Tetration.Powers.not_leftAbsorbant

theorem left_absorbant_where_defined :
    Partial.WhereDefined.LeftAbsorbant (Odbas.Tetration.Tetration (fun a b c => Odbas.Powers.Defined a b ∧ (a : ℝ) ^ (b : ℝ) = c) : ℚ → ℚ → ℚ → Prop) :=
  p.leftAbsorbant

theorem well_defined :
    Partial.WellDefined (Odbas.Tetration.Tetration (fun a b c => Odbas.Powers.Defined a b ∧ (a : ℝ) ^ (b : ℝ) = c) : ℚ → ℚ → ℚ → Prop) :=
  p.wellDefined

theorem right_unital :
    Partial.RightUnital (Odbas.Tetration.Tetration (fun a b c => Odbas.Powers.Defined a b ∧ (a : ℝ) ^ (b : ℝ) = c) : ℚ → ℚ → ℚ → Prop) :=
  p.rightUnital

theorem left_involutory :
    ¬ Partial.LeftInvolutory (Odbas.Tetration.Tetration (fun a b c => Odbas.Powers.Defined a b ∧ (a : ℝ) ^ (b : ℝ) = c) : ℚ → ℚ → ℚ → Prop) :=
  Repeats.not_closed closed

theorem torsion_free :
    ¬ Partial.TorsionFree (Odbas.Tetration.Tetration (fun a b c => Odbas.Powers.Defined a b ∧ (a : ℝ) ^ (b : ℝ) = c) : ℚ → ℚ → ℚ → Prop) :=
  Repeats.not_unital well_defined unital

theorem diassociative :
    ¬ Partial.Diassociative (Odbas.Tetration.Tetration (fun a b c => Odbas.Powers.Defined a b ∧ (a : ℝ) ^ (b : ℝ) = c) : ℚ → ℚ → ℚ → Prop) :=
  Repeats.not_flexible flexible

theorem functionally_complete :
    ¬ Partial.FunctionallyComplete (Odbas.Tetration.Tetration (fun a b c => Odbas.Powers.Defined a b ∧ (a : ℝ) ^ (b : ℝ) = c) : ℚ → ℚ → ℚ → Prop) :=
  Repeats.not_complete_of (z := 1) (b := 0) (fun _ h => p.from_one h) zero_ne_one

theorem semisymmetric :
    ¬ Partial.Semisymmetric (Odbas.Tetration.Tetration (fun a b c => Odbas.Powers.Defined a b ∧ (a : ℝ) ^ (b : ℝ) = c) : ℚ → ℚ → ℚ → Prop) :=
  Partial.not_semisymmetric_of closed

theorem inverse_property :
    ¬ Partial.InverseProperty (Odbas.Tetration.Tetration (fun a b c => Odbas.Powers.Defined a b ∧ (a : ℝ) ^ (b : ℝ) = c) : ℚ → ℚ → ℚ → Prop) :=
  Partial.not_inverseProperty_of closed

theorem nilpotent :
    ¬ Partial.Nilpotent (Odbas.Tetration.Tetration (fun a b c => Odbas.Powers.Defined a b ∧ (a : ℝ) ^ (b : ℝ) = c) : ℚ → ℚ → ℚ → Prop) :=
  Partial.not_nilpotent_of closed

theorem solvable :
    ¬ Partial.Solvable (Odbas.Tetration.Tetration (fun a b c => Odbas.Powers.Defined a b ∧ (a : ℝ) ^ (b : ℝ) = c) : ℚ → ℚ → ℚ → Prop) :=
  Partial.not_solvable_of closed

theorem simple :
    ¬ Partial.Simple (Odbas.Tetration.Tetration (fun a b c => Odbas.Powers.Defined a b ∧ (a : ℝ) ^ (b : ℝ) = c) : ℚ → ℚ → ℚ → Prop) :=
  Partial.not_simple_of closed

theorem left_regular :
    ¬ Partial.LeftRegular (Odbas.Tetration.Tetration (fun a b c => Odbas.Powers.Defined a b ∧ (a : ℝ) ^ (b : ℝ) = c) : ℚ → ℚ → ℚ → Prop) :=
  LeftRegular.not_of_unital well_defined right_unital idempotent

theorem radicable :
    ¬ Partial.Radicable (Odbas.Tetration.Tetration (fun a b c => Odbas.Powers.Defined a b ∧ (a : ℝ) ^ (b : ℝ) = c) : ℚ → ℚ → ℚ → Prop) :=
  Radicable.Parts.not_tetration p

end binary.rat.tetration
