import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Tactic.NormNum
import Odbas.LeftRegular
import Odbas.NearMisses
import Odbas.Powers
import Odbas.Radicable
import Odbas.Repeats

/-! (ℂ, √) -/

namespace binary.complex.root
open Odbas

private theorem r : Powers.Roots (fun a b c => ∃ n : ℕ, n ≠ 0 ∧ b = n ∧ a ^ (n : ℂ)⁻¹ = c : ℂ → ℂ → ℂ → Prop) where
  whole := fun ⟨n, n0, e, h⟩ => ⟨n, n0, e, by rw [← h]; exact Complex.cpow_nat_inv_pow _ n0⟩
  value m n n0 := ⟨n, n0, rfl, by
    have : ((m : ℂ) ^ n) = (((m : ℝ) ^ n : ℝ) : ℂ) := by push_cast; rfl
    rw [this, show ((n : ℂ)⁻¹) = (((n : ℝ)⁻¹ : ℝ) : ℂ) by push_cast; rfl,
      ← Complex.ofReal_cpow (by positivity), Real.pow_rpow_inv_natCast m.cast_nonneg n0,
      Complex.ofReal_natCast]⟩
  same := fun ⟨n, _, e, h⟩ ⟨m, _, e', h'⟩ => by
    obtain rfl : n = m := by exact_mod_cast e.symm.trans e'
    exact h.symm.trans h'
private theorem one (a : ℂ) : (fun a b c => ∃ n : ℕ, n ≠ 0 ∧ b = n ∧ a ^ (n : ℂ)⁻¹ = c : ℂ → ℂ → ℂ → Prop) a 1 a :=
  ⟨1, one_ne_zero, by simp, by simp⟩

theorem closed :
    ¬ Partial.Closed (fun a b c => ∃ n : ℕ, n ≠ 0 ∧ b = n ∧ a ^ (n : ℂ)⁻¹ = c : ℂ → ℂ → ℂ → Prop) :=
  Powers.not_closed r

theorem well_defined :
    Partial.WellDefined (fun a b c => ∃ n : ℕ, n ≠ 0 ∧ b = n ∧ a ^ (n : ℂ)⁻¹ = c : ℂ → ℂ → ℂ → Prop) :=
  Powers.wellDefined r

theorem associative :
    ¬ Partial.Associative (fun a b c => ∃ n : ℕ, n ≠ 0 ∧ b = n ∧ a ^ (n : ℂ)⁻¹ = c : ℂ → ℂ → ℂ → Prop) :=
  Powers.not_associative r

theorem flexible :
    ¬ Partial.Flexible (fun a b c => ∃ n : ℕ, n ≠ 0 ∧ b = n ∧ a ^ (n : ℂ)⁻¹ = c : ℂ → ℂ → ℂ → Prop) :=
  Powers.not_flexible r

theorem commutative :
    ¬ Partial.Commutative (fun a b c => ∃ n : ℕ, n ≠ 0 ∧ b = n ∧ a ^ (n : ℂ)⁻¹ = c : ℂ → ℂ → ℂ → Prop) :=
  Powers.not_commutative r

theorem unipotent :
    ¬ Partial.Unipotent (fun a b c => ∃ n : ℕ, n ≠ 0 ∧ b = n ∧ a ^ (n : ℂ)⁻¹ = c : ℂ → ℂ → ℂ → Prop) :=
  Powers.not_unipotent r

theorem left_zeropotent :
    ¬ Partial.LeftZeropotent (fun a b c => ∃ n : ℕ, n ≠ 0 ∧ b = n ∧ a ^ (n : ℂ)⁻¹ = c : ℂ → ℂ → ℂ → Prop) :=
  Powers.not_leftZeropotent r

theorem right_zeropotent :
    ¬ Partial.RightZeropotent (fun a b c => ∃ n : ℕ, n ≠ 0 ∧ b = n ∧ a ^ (n : ℂ)⁻¹ = c : ℂ → ℂ → ℂ → Prop) :=
  Powers.not_rightZeropotent r

theorem left_unar :
    ¬ Partial.LeftUnar (fun a b c => ∃ n : ℕ, n ≠ 0 ∧ b = n ∧ a ^ (n : ℂ)⁻¹ = c : ℂ → ℂ → ℂ → Prop) :=
  Powers.not_leftUnar r

theorem right_unar :
    ¬ Partial.RightUnar (fun a b c => ∃ n : ℕ, n ≠ 0 ∧ b = n ∧ a ^ (n : ℂ)⁻¹ = c : ℂ → ℂ → ℂ → Prop) :=
  Powers.not_rightUnar r

theorem left_autodistributive :
    ¬ Partial.LeftAutodistributive (fun a b c => ∃ n : ℕ, n ≠ 0 ∧ b = n ∧ a ^ (n : ℂ)⁻¹ = c : ℂ → ℂ → ℂ → Prop) :=
  Powers.not_leftAutodistributive r

theorem right_autodistributive :
    ¬ Partial.RightAutodistributive (fun a b c => ∃ n : ℕ, n ≠ 0 ∧ b = n ∧ a ^ (n : ℂ)⁻¹ = c : ℂ → ℂ → ℂ → Prop) :=
  Powers.not_rightAutodistributive r

theorem left_alternative :
    ¬ Partial.LeftAlternative (fun a b c => ∃ n : ℕ, n ≠ 0 ∧ b = n ∧ a ^ (n : ℂ)⁻¹ = c : ℂ → ℂ → ℂ → Prop) :=
  Powers.not_leftAlternative r

theorem right_alternative :
    ¬ Partial.RightAlternative (fun a b c => ∃ n : ℕ, n ≠ 0 ∧ b = n ∧ a ^ (n : ℂ)⁻¹ = c : ℂ → ℂ → ℂ → Prop) :=
  Powers.not_rightAlternative r

theorem moufang :
    ¬ Partial.Moufang (fun a b c => ∃ n : ℕ, n ≠ 0 ∧ b = n ∧ a ^ (n : ℂ)⁻¹ = c : ℂ → ℂ → ℂ → Prop) :=
  Powers.not_moufang r

theorem left_semimedial :
    ¬ Partial.LeftSemimedial (fun a b c => ∃ n : ℕ, n ≠ 0 ∧ b = n ∧ a ^ (n : ℂ)⁻¹ = c : ℂ → ℂ → ℂ → Prop) :=
  Powers.not_leftSemimedial r

theorem right_semimedial :
    ¬ Partial.RightSemimedial (fun a b c => ∃ n : ℕ, n ≠ 0 ∧ b = n ∧ a ^ (n : ℂ)⁻¹ = c : ℂ → ℂ → ℂ → Prop) :=
  Powers.not_rightSemimedial r

theorem medial :
    ¬ Partial.Medial (fun a b c => ∃ n : ℕ, n ≠ 0 ∧ b = n ∧ a ^ (n : ℂ)⁻¹ = c : ℂ → ℂ → ℂ → Prop) :=
  Powers.not_medial r

theorem left_cancellative :
    ¬ Partial.LeftCancellative (fun a b c => ∃ n : ℕ, n ≠ 0 ∧ b = n ∧ a ^ (n : ℂ)⁻¹ = c : ℂ → ℂ → ℂ → Prop) :=
  Powers.not_leftCancellative r

theorem right_absorbant :
    ¬ Partial.RightAbsorbant (fun a b c => ∃ n : ℕ, n ≠ 0 ∧ b = n ∧ a ^ (n : ℂ)⁻¹ = c : ℂ → ℂ → ℂ → Prop) :=
  Powers.not_rightAbsorbant r

theorem right_divisible :
    ¬ Partial.RightDivisible (fun a b c => ∃ n : ℕ, n ≠ 0 ∧ b = n ∧ a ^ (n : ℂ)⁻¹ = c : ℂ → ℂ → ℂ → Prop) :=
  Powers.not_rightDivisible r

theorem jordan_identity :
    Partial.JordanIdentity (fun a b c => ∃ n : ℕ, n ≠ 0 ∧ b = n ∧ a ^ (n : ℂ)⁻¹ = c : ℂ → ℂ → ℂ → Prop) :=
  Powers.jordanIdentity r

theorem right_cancellative :
    Partial.RightCancellative (fun a b c => ∃ n : ℕ, n ≠ 0 ∧ b = n ∧ a ^ (n : ℂ)⁻¹ = c : ℂ → ℂ → ℂ → Prop) :=
  Powers.rightCancellative r

theorem right_unital :
    Partial.RightUnital (fun a b c => ∃ n : ℕ, n ≠ 0 ∧ b = n ∧ a ^ (n : ℂ)⁻¹ = c : ℂ → ℂ → ℂ → Prop) :=
  Powers.rightUnital r one

theorem left_unital :
    ¬ Partial.LeftUnital (fun a b c => ∃ n : ℕ, n ≠ 0 ∧ b = n ∧ a ^ (n : ℂ)⁻¹ = c : ℂ → ℂ → ℂ → Prop) :=
  Partial.not_leftUnital (Powers.no r)

theorem weakly_inversible :
    ¬ Partial.WeaklyInversible (fun a b c => ∃ n : ℕ, n ≠ 0 ∧ b = n ∧ a ^ (n : ℂ)⁻¹ = c : ℂ → ℂ → ℂ → Prop) :=
  Partial.not_weaklyInversible (Powers.no r)

theorem regular :
    ¬ Partial.Regular (fun a b c => ∃ n : ℕ, n ≠ 0 ∧ b = n ∧ a ^ (n : ℂ)⁻¹ = c : ℂ → ℂ → ℂ → Prop) :=
  Partial.not_regular (Powers.no r)

theorem uniquely_regular :
    ¬ Partial.UniquelyRegular (fun a b c => ∃ n : ℕ, n ≠ 0 ∧ b = n ∧ a ^ (n : ℂ)⁻¹ = c : ℂ → ℂ → ℂ → Prop) :=
  Partial.not_uniquelyRegular (Powers.no r)

theorem absorbant :
    ¬ Partial.Absorbant (fun a b c => ∃ n : ℕ, n ≠ 0 ∧ b = n ∧ a ^ (n : ℂ)⁻¹ = c : ℂ → ℂ → ℂ → Prop) :=
  Partial.not_absorbant (Powers.no r)

theorem left_absorbant :
    ¬ Partial.LeftAbsorbant (fun a b c => ∃ n : ℕ, n ≠ 0 ∧ b = n ∧ a ^ (n : ℂ)⁻¹ = c : ℂ → ℂ → ℂ → Prop) :=
  Partial.not_leftAbsorbant (Powers.no r)

theorem left_absorbant_where_defined :
    Partial.WhereDefined.LeftAbsorbant (fun a b c => ∃ n : ℕ, n ≠ 0 ∧ b = n ∧ a ^ (n : ℂ)⁻¹ = c : ℂ → ℂ → ℂ → Prop) :=
  Powers.leftAbsorbant r

theorem idempotent :
    ¬ Partial.Idempotent (fun a b c => ∃ n : ℕ, n ≠ 0 ∧ b = n ∧ a ^ (n : ℂ)⁻¹ = c : ℂ → ℂ → ℂ → Prop) :=
  Partial.not_idempotent (Powers.no r)

theorem conservative :
    ¬ Partial.Conservative (fun a b c => ∃ n : ℕ, n ≠ 0 ∧ b = n ∧ a ^ (n : ℂ)⁻¹ = c : ℂ → ℂ → ℂ → Prop) :=
  Partial.not_conservative (Powers.no r)

theorem left_zero :
    ¬ Partial.LeftZero (fun a b c => ∃ n : ℕ, n ≠ 0 ∧ b = n ∧ a ^ (n : ℂ)⁻¹ = c : ℂ → ℂ → ℂ → Prop) :=
  Partial.not_leftZero (Powers.no r)

theorem right_zero :
    ¬ Partial.RightZero (fun a b c => ∃ n : ℕ, n ≠ 0 ∧ b = n ∧ a ^ (n : ℂ)⁻¹ = c : ℂ → ℂ → ℂ → Prop) :=
  Partial.not_rightZero (Powers.no r)

theorem central :
    ¬ Partial.Central (fun a b c => ∃ n : ℕ, n ≠ 0 ∧ b = n ∧ a ^ (n : ℂ)⁻¹ = c : ℂ → ℂ → ℂ → Prop) :=
  Partial.not_central (Powers.no r)

theorem left_divisible :
    ¬ Partial.LeftDivisible (fun a b c => ∃ n : ℕ, n ≠ 0 ∧ b = n ∧ a ^ (n : ℂ)⁻¹ = c : ℂ → ℂ → ℂ → Prop) :=
  Partial.not_leftDivisible (Powers.no r)

theorem unital :
    ¬ Partial.Unital (fun a b c => ∃ n : ℕ, n ≠ 0 ∧ b = n ∧ a ^ (n : ℂ)⁻¹ = c : ℂ → ℂ → ℂ → Prop) :=
  Partial.unital_of_no_neutral (Partial.no_neutral (Powers.no r))

theorem centerless :
    ¬ Partial.Centerless (fun a b c => ∃ n : ℕ, n ≠ 0 ∧ b = n ∧ a ^ (n : ℂ)⁻¹ = c : ℂ → ℂ → ℂ → Prop) :=
  Partial.centerless_of_no_neutral (Partial.no_neutral (Powers.no r))

theorem inversible :
    ¬ Partial.Inversible (fun a b c => ∃ n : ℕ, n ≠ 0 ∧ b = n ∧ a ^ (n : ℂ)⁻¹ = c : ℂ → ℂ → ℂ → Prop) :=
  Partial.inversible_of_no_neutral (Partial.no_neutral (Powers.no r))

theorem left_inversible :
    ¬ Partial.LeftInversible (fun a b c => ∃ n : ℕ, n ≠ 0 ∧ b = n ∧ a ^ (n : ℂ)⁻¹ = c : ℂ → ℂ → ℂ → Prop) :=
  Partial.leftInversible_of_no_neutral (Partial.no_neutral (Powers.no r))

theorem right_inversible :
    ¬ Partial.RightInversible (fun a b c => ∃ n : ℕ, n ≠ 0 ∧ b = n ∧ a ^ (n : ℂ)⁻¹ = c : ℂ → ℂ → ℂ → Prop) :=
  Partial.rightInversible_of_no_neutral (Partial.no_neutral (Powers.no r))

theorem anticommutative :
    ¬ Partial.Anticommutative (fun a b c => ∃ n : ℕ, n ≠ 0 ∧ b = n ∧ a ^ (n : ℂ)⁻¹ = c : ℂ → ℂ → ℂ → Prop) :=
  Partial.anticommutative_of_no_neutral (Partial.no_neutral (Powers.no r))

theorem left_anticommutative :
    ¬ Partial.LeftAnticommutative (fun a b c => ∃ n : ℕ, n ≠ 0 ∧ b = n ∧ a ^ (n : ℂ)⁻¹ = c : ℂ → ℂ → ℂ → Prop) :=
  Partial.leftAnticommutative_of_no_neutral (Partial.no_neutral (Powers.no r))

theorem right_anticommutative :
    ¬ Partial.RightAnticommutative (fun a b c => ∃ n : ℕ, n ≠ 0 ∧ b = n ∧ a ^ (n : ℂ)⁻¹ = c : ℂ → ℂ → ℂ → Prop) :=
  Partial.rightAnticommutative_of_no_neutral (Partial.no_neutral (Powers.no r))

theorem periodic :
    ¬ Partial.Periodic (fun a b c => ∃ n : ℕ, n ≠ 0 ∧ b = n ∧ a ^ (n : ℂ)⁻¹ = c : ℂ → ℂ → ℂ → Prop) :=
  Partial.periodic_of_no_neutral (Partial.no_neutral (Powers.no r))

theorem power_associative :
    ¬ Partial.PowerAssociative (fun a b c => ∃ n : ℕ, n ≠ 0 ∧ b = n ∧ a ^ (n : ℂ)⁻¹ = c : ℂ → ℂ → ℂ → Prop) :=
  Powers.not_powerAssociative r ⟨2, two_ne_zero, rfl, rfl⟩ ⟨2, two_ne_zero, rfl, rfl⟩

theorem left_involutory :
    ¬ Partial.LeftInvolutory (fun a b c => ∃ n : ℕ, n ≠ 0 ∧ b = n ∧ a ^ (n : ℂ)⁻¹ = c : ℂ → ℂ → ℂ → Prop) :=
  Repeats.not_closed closed

theorem torsion_free :
    ¬ Partial.TorsionFree (fun a b c => ∃ n : ℕ, n ≠ 0 ∧ b = n ∧ a ^ (n : ℂ)⁻¹ = c : ℂ → ℂ → ℂ → Prop) :=
  Repeats.not_unital well_defined unital

theorem diassociative :
    ¬ Partial.Diassociative (fun a b c => ∃ n : ℕ, n ≠ 0 ∧ b = n ∧ a ^ (n : ℂ)⁻¹ = c : ℂ → ℂ → ℂ → Prop) :=
  Repeats.not_flexible flexible

theorem functionally_complete :
    ¬ Partial.FunctionallyComplete (fun a b c => ∃ n : ℕ, n ≠ 0 ∧ b = n ∧ a ^ (n : ℂ)⁻¹ = c : ℂ → ℂ → ℂ → Prop) :=
  Repeats.not_complete_of (z := 0) (b := 1) (fun v ⟨n, n0, e, _⟩ => absurd (by exact_mod_cast e.symm) n0) one_ne_zero

theorem semisymmetric :
    ¬ Partial.Semisymmetric (fun a b c => ∃ n : ℕ, n ≠ 0 ∧ b = n ∧ a ^ (n : ℂ)⁻¹ = c : ℂ → ℂ → ℂ → Prop) :=
  Partial.not_semisymmetric_of closed

theorem inverse_property :
    ¬ Partial.InverseProperty (fun a b c => ∃ n : ℕ, n ≠ 0 ∧ b = n ∧ a ^ (n : ℂ)⁻¹ = c : ℂ → ℂ → ℂ → Prop) :=
  Partial.not_inverseProperty_of closed

theorem nilpotent :
    ¬ Partial.Nilpotent (fun a b c => ∃ n : ℕ, n ≠ 0 ∧ b = n ∧ a ^ (n : ℂ)⁻¹ = c : ℂ → ℂ → ℂ → Prop) :=
  Partial.not_nilpotent_of closed

theorem solvable :
    ¬ Partial.Solvable (fun a b c => ∃ n : ℕ, n ≠ 0 ∧ b = n ∧ a ^ (n : ℂ)⁻¹ = c : ℂ → ℂ → ℂ → Prop) :=
  Partial.not_solvable_of closed

theorem simple :
    ¬ Partial.Simple (fun a b c => ∃ n : ℕ, n ≠ 0 ∧ b = n ∧ a ^ (n : ℂ)⁻¹ = c : ℂ → ℂ → ℂ → Prop) :=
  Partial.not_simple_of closed

theorem left_regular :
    ¬ Partial.LeftRegular (fun a b c => ∃ n : ℕ, n ≠ 0 ∧ b = n ∧ a ^ (n : ℂ)⁻¹ = c : ℂ → ℂ → ℂ → Prop) :=
  LeftRegular.not_of_unital well_defined right_unital idempotent

theorem radicable :
    ¬ Partial.Radicable (fun a b c => ∃ n : ℕ, n ≠ 0 ∧ b = n ∧ a ^ (n : ℂ)⁻¹ = c : ℂ → ℂ → ℂ → Prop) :=
  Radicable.Parts.not_root (a := 2) fun x ⟨n, n0, e, h⟩ => ⟨n, by
    have k : ((n : ℂ) ^ (n : ℂ)⁻¹) ^ n = n := Complex.cpow_nat_inv_pow _ n0
    rw [e] at h; rw [h] at k; exact_mod_cast k⟩

end binary.complex.root
