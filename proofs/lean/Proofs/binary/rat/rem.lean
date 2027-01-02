import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Order.Ring.Rat
import Mathlib.Data.Rat.Floor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Odbas.LeftRegular
import Odbas.NearMisses
import Odbas.Radicable
import Odbas.RealRemainders
import Odbas.Repeats
import Odbas.Symmetries

/-! (ℚ, rem) -/

namespace binary.rat.rem
open Odbas

theorem closed :
    ¬ Partial.Closed (fun a b c => 0 ≤ a * c ∧ |c| < |b| ∧ ∃ q : ℤ, a = q * b + c : ℚ → ℚ → ℚ → Prop) :=
  Partial.not_closed Remainders.rem_small.no

theorem closed_except :
    Partial.Except.Closed (fun a b c => 0 ≤ a * c ∧ |c| < |b| ∧ ∃ q : ℤ, a = q * b + c : ℚ → ℚ → ℚ → Prop) 0 :=
  Remainders.rem_closed

theorem unital :
    ¬ Partial.Unital (fun a b c => 0 ≤ a * c ∧ |c| < |b| ∧ ∃ q : ℤ, a = q * b + c : ℚ → ℚ → ℚ → Prop) :=
  Partial.unital_of_no_neutral (Partial.no_neutral Remainders.rem_small.no)

theorem left_unital :
    ¬ Partial.LeftUnital (fun a b c => 0 ≤ a * c ∧ |c| < |b| ∧ ∃ q : ℤ, a = q * b + c : ℚ → ℚ → ℚ → Prop) :=
  Partial.not_leftUnital Remainders.rem_small.no

theorem right_unital :
    ¬ Partial.RightUnital (fun a b c => 0 ≤ a * c ∧ |c| < |b| ∧ ∃ q : ℤ, a = q * b + c : ℚ → ℚ → ℚ → Prop) :=
  Remainders.not_rightUnital Remainders.rem_small

theorem inversible :
    ¬ Partial.Inversible (fun a b c => 0 ≤ a * c ∧ |c| < |b| ∧ ∃ q : ℤ, a = q * b + c : ℚ → ℚ → ℚ → Prop) :=
  Partial.inversible_of_no_neutral (Partial.no_neutral Remainders.rem_small.no)

theorem left_inversible :
    ¬ Partial.LeftInversible (fun a b c => 0 ≤ a * c ∧ |c| < |b| ∧ ∃ q : ℤ, a = q * b + c : ℚ → ℚ → ℚ → Prop) :=
  Partial.leftInversible_of_no_neutral (Partial.no_neutral Remainders.rem_small.no)

theorem right_inversible :
    ¬ Partial.RightInversible (fun a b c => 0 ≤ a * c ∧ |c| < |b| ∧ ∃ q : ℤ, a = q * b + c : ℚ → ℚ → ℚ → Prop) :=
  Partial.rightInversible_of_no_neutral (Partial.no_neutral Remainders.rem_small.no)

theorem weakly_inversible :
    ¬ Partial.WeaklyInversible (fun a b c => 0 ≤ a * c ∧ |c| < |b| ∧ ∃ q : ℤ, a = q * b + c : ℚ → ℚ → ℚ → Prop) :=
  Partial.not_weaklyInversible Remainders.rem_small.no

theorem regular :
    ¬ Partial.Regular (fun a b c => 0 ≤ a * c ∧ |c| < |b| ∧ ∃ q : ℤ, a = q * b + c : ℚ → ℚ → ℚ → Prop) :=
  Partial.not_regular Remainders.rem_small.no

theorem uniquely_regular :
    ¬ Partial.UniquelyRegular (fun a b c => 0 ≤ a * c ∧ |c| < |b| ∧ ∃ q : ℤ, a = q * b + c : ℚ → ℚ → ℚ → Prop) :=
  Partial.not_uniquelyRegular Remainders.rem_small.no

theorem left_cancellative :
    ¬ Partial.LeftCancellative (fun a b c => 0 ≤ a * c ∧ |c| < |b| ∧ ∃ q : ℤ, a = q * b + c : ℚ → ℚ → ℚ → Prop) :=
  Remainders.not_leftCancellative Remainders.rem_small

theorem right_cancellative :
    ¬ Partial.RightCancellative (fun a b c => 0 ≤ a * c ∧ |c| < |b| ∧ ∃ q : ℤ, a = q * b + c : ℚ → ℚ → ℚ → Prop) :=
  Remainders.not_rightCancellative Remainders.rem_small

theorem associative :
    ¬ Partial.Associative (fun a b c => 0 ≤ a * c ∧ |c| < |b| ∧ ∃ q : ℤ, a = q * b + c : ℚ → ℚ → ℚ → Prop) :=
  Remainders.not_associative Remainders.rem_small

theorem flexible :
    ¬ Partial.Flexible (fun a b c => 0 ≤ a * c ∧ |c| < |b| ∧ ∃ q : ℤ, a = q * b + c : ℚ → ℚ → ℚ → Prop) :=
  Remainders.not_flexible Remainders.rem_small

theorem commutative :
    ¬ Partial.Commutative (fun a b c => 0 ≤ a * c ∧ |c| < |b| ∧ ∃ q : ℤ, a = q * b + c : ℚ → ℚ → ℚ → Prop) :=
  Partial.not_commutative Remainders.rem_small.no ((Remainders.rem_small.zero_one _).mpr rfl)

theorem centerless :
    ¬ Partial.Centerless (fun a b c => 0 ≤ a * c ∧ |c| < |b| ∧ ∃ q : ℤ, a = q * b + c : ℚ → ℚ → ℚ → Prop) :=
  Partial.centerless_of_no_neutral (Partial.no_neutral Remainders.rem_small.no)

theorem anticommutative :
    ¬ Partial.Anticommutative (fun a b c => 0 ≤ a * c ∧ |c| < |b| ∧ ∃ q : ℤ, a = q * b + c : ℚ → ℚ → ℚ → Prop) :=
  Partial.anticommutative_of_no_neutral (Partial.no_neutral Remainders.rem_small.no)

theorem left_anticommutative :
    ¬ Partial.LeftAnticommutative (fun a b c => 0 ≤ a * c ∧ |c| < |b| ∧ ∃ q : ℤ, a = q * b + c : ℚ → ℚ → ℚ → Prop) :=
  Partial.leftAnticommutative_of_no_neutral (Partial.no_neutral Remainders.rem_small.no)

theorem right_anticommutative :
    ¬ Partial.RightAnticommutative (fun a b c => 0 ≤ a * c ∧ |c| < |b| ∧ ∃ q : ℤ, a = q * b + c : ℚ → ℚ → ℚ → Prop) :=
  Partial.rightAnticommutative_of_no_neutral (Partial.no_neutral Remainders.rem_small.no)

theorem absorbant :
    ¬ Partial.Absorbant (fun a b c => 0 ≤ a * c ∧ |c| < |b| ∧ ∃ q : ℤ, a = q * b + c : ℚ → ℚ → ℚ → Prop) :=
  Partial.not_absorbant Remainders.rem_small.no

theorem left_absorbant :
    ¬ Partial.LeftAbsorbant (fun a b c => 0 ≤ a * c ∧ |c| < |b| ∧ ∃ q : ℤ, a = q * b + c : ℚ → ℚ → ℚ → Prop) :=
  Partial.not_leftAbsorbant Remainders.rem_small.no

theorem left_absorbant_where_defined :
    Partial.WhereDefined.LeftAbsorbant (fun a b c => 0 ≤ a * c ∧ |c| < |b| ∧ ∃ q : ℤ, a = q * b + c : ℚ → ℚ → ℚ → Prop) :=
  Remainders.leftAbsorbant Remainders.rem_small

theorem right_absorbant :
    ¬ Partial.RightAbsorbant (fun a b c => 0 ≤ a * c ∧ |c| < |b| ∧ ∃ q : ℤ, a = q * b + c : ℚ → ℚ → ℚ → Prop) :=
  Remainders.not_rightAbsorbant Remainders.rem_small

theorem idempotent :
    ¬ Partial.Idempotent (fun a b c => 0 ≤ a * c ∧ |c| < |b| ∧ ∃ q : ℤ, a = q * b + c : ℚ → ℚ → ℚ → Prop) :=
  Partial.not_idempotent Remainders.rem_small.no

theorem conservative :
    ¬ Partial.Conservative (fun a b c => 0 ≤ a * c ∧ |c| < |b| ∧ ∃ q : ℤ, a = q * b + c : ℚ → ℚ → ℚ → Prop) :=
  Partial.not_conservative Remainders.rem_small.no

theorem unipotent :
    ¬ Partial.Unipotent (fun a b c => 0 ≤ a * c ∧ |c| < |b| ∧ ∃ q : ℤ, a = q * b + c : ℚ → ℚ → ℚ → Prop) :=
  Partial.not_unipotent Remainders.rem_small.no ((Remainders.rem_small.one_one _).mpr rfl)

theorem unipotent_where_defined :
    Partial.WhereDefined.Unipotent (fun a b c => 0 ≤ a * c ∧ |c| < |b| ∧ ∃ q : ℤ, a = q * b + c : ℚ → ℚ → ℚ → Prop) :=
  Remainders.unipotent Remainders.rem_small

theorem periodic :
    ¬ Partial.Periodic (fun a b c => 0 ≤ a * c ∧ |c| < |b| ∧ ∃ q : ℤ, a = q * b + c : ℚ → ℚ → ℚ → Prop) :=
  Partial.periodic_of_no_neutral (Partial.no_neutral Remainders.rem_small.no)

theorem left_zeropotent :
    ¬ Partial.LeftZeropotent (fun a b c => 0 ≤ a * c ∧ |c| < |b| ∧ ∃ q : ℤ, a = q * b + c : ℚ → ℚ → ℚ → Prop) :=
  Remainders.not_leftZeropotent Remainders.rem_small

theorem right_zeropotent :
    ¬ Partial.RightZeropotent (fun a b c => 0 ≤ a * c ∧ |c| < |b| ∧ ∃ q : ℤ, a = q * b + c : ℚ → ℚ → ℚ → Prop) :=
  Partial.not_rightZeropotent Remainders.rem_small.no ((Remainders.rem_small.one_one _).mpr rfl)

theorem right_zeropotent_where_defined :
    Partial.WhereDefined.RightZeropotent (fun a b c => 0 ≤ a * c ∧ |c| < |b| ∧ ∃ q : ℤ, a = q * b + c : ℚ → ℚ → ℚ → Prop) :=
  Remainders.rightZeropotent Remainders.rem_small

theorem well_defined :
    Partial.WellDefined (fun a b c => 0 ≤ a * c ∧ |c| < |b| ∧ ∃ q : ℤ, a = q * b + c : ℚ → ℚ → ℚ → Prop) :=
  by
  rintro a b c d x y rfl rfl h g; exact Remainders.rem_unique h g

theorem left_unar :
    ¬ Partial.LeftUnar (fun a b c => 0 ≤ a * c ∧ |c| < |b| ∧ ∃ q : ℤ, a = q * b + c : ℚ → ℚ → ℚ → Prop) :=
  Partial.not_leftUnar Remainders.rem_small.no ((Remainders.rem_small.one_two _).mpr rfl)

theorem right_unar :
    ¬ Partial.RightUnar (fun a b c => 0 ≤ a * c ∧ |c| < |b| ∧ ∃ q : ℤ, a = q * b + c : ℚ → ℚ → ℚ → Prop) :=
  Remainders.not_rightUnar Remainders.rem_small

theorem left_zero :
    ¬ Partial.LeftZero (fun a b c => 0 ≤ a * c ∧ |c| < |b| ∧ ∃ q : ℤ, a = q * b + c : ℚ → ℚ → ℚ → Prop) :=
  Partial.not_leftZero Remainders.rem_small.no

theorem right_zero :
    ¬ Partial.RightZero (fun a b c => 0 ≤ a * c ∧ |c| < |b| ∧ ∃ q : ℤ, a = q * b + c : ℚ → ℚ → ℚ → Prop) :=
  Partial.not_rightZero Remainders.rem_small.no

theorem left_autodistributive :
    ¬ Partial.LeftAutodistributive (fun a b c => 0 ≤ a * c ∧ |c| < |b| ∧ ∃ q : ℤ, a = q * b + c : ℚ → ℚ → ℚ → Prop) :=
  Remainders.not_leftAutodistributive Remainders.rem_small

theorem right_autodistributive :
    ¬ Partial.RightAutodistributive (fun a b c => 0 ≤ a * c ∧ |c| < |b| ∧ ∃ q : ℤ, a = q * b + c : ℚ → ℚ → ℚ → Prop) :=
  Remainders.not_rightAutodistributive Remainders.rem_small

theorem power_associative :
    ¬ Partial.PowerAssociative (fun a b c => 0 ≤ a * c ∧ |c| < |b| ∧ ∃ q : ℤ, a = q * b + c : ℚ → ℚ → ℚ → Prop) :=
  Remainders.not_powerAssociative Remainders.rem_small

theorem moufang :
    ¬ Partial.Moufang (fun a b c => 0 ≤ a * c ∧ |c| < |b| ∧ ∃ q : ℤ, a = q * b + c : ℚ → ℚ → ℚ → Prop) :=
  Remainders.not_moufang Remainders.rem_small

theorem left_alternative :
    ¬ Partial.LeftAlternative (fun a b c => 0 ≤ a * c ∧ |c| < |b| ∧ ∃ q : ℤ, a = q * b + c : ℚ → ℚ → ℚ → Prop) :=
  Remainders.not_leftAlternative Remainders.rem_small

theorem right_alternative :
    ¬ Partial.RightAlternative (fun a b c => 0 ≤ a * c ∧ |c| < |b| ∧ ∃ q : ℤ, a = q * b + c : ℚ → ℚ → ℚ → Prop) :=
  Remainders.not_rightAlternative Remainders.rem_small

theorem left_semimedial :
    ¬ Partial.LeftSemimedial (fun a b c => 0 ≤ a * c ∧ |c| < |b| ∧ ∃ q : ℤ, a = q * b + c : ℚ → ℚ → ℚ → Prop) :=
  Remainders.not_leftSemimedial Remainders.rem_small

theorem right_semimedial :
    ¬ Partial.RightSemimedial (fun a b c => 0 ≤ a * c ∧ |c| < |b| ∧ ∃ q : ℤ, a = q * b + c : ℚ → ℚ → ℚ → Prop) :=
  Remainders.not_rightSemimedial Remainders.rem_small

theorem medial :
    ¬ Partial.Medial (fun a b c => 0 ≤ a * c ∧ |c| < |b| ∧ ∃ q : ℤ, a = q * b + c : ℚ → ℚ → ℚ → Prop) :=
  Remainders.not_medial Remainders.rem_small

theorem jordan_identity :
    Partial.JordanIdentity (fun a b c => 0 ≤ a * c ∧ |c| < |b| ∧ ∃ q : ℤ, a = q * b + c : ℚ → ℚ → ℚ → Prop) :=
  Remainders.jordanIdentity Remainders.rem_small

theorem central :
    ¬ Partial.Central (fun a b c => 0 ≤ a * c ∧ |c| < |b| ∧ ∃ q : ℤ, a = q * b + c : ℚ → ℚ → ℚ → Prop) :=
  Partial.not_central Remainders.rem_small.no

theorem left_divisible :
    ¬ Partial.LeftDivisible (fun a b c => 0 ≤ a * c ∧ |c| < |b| ∧ ∃ q : ℤ, a = q * b + c : ℚ → ℚ → ℚ → Prop) :=
  Partial.not_leftDivisible Remainders.rem_small.no

theorem right_divisible :
    ¬ Partial.RightDivisible (fun a b c => 0 ≤ a * c ∧ |c| < |b| ∧ ∃ q : ℤ, a = q * b + c : ℚ → ℚ → ℚ → Prop) :=
  Remainders.not_rightDivisible Remainders.rem_small

theorem left_involutory :
    ¬ Partial.LeftInvolutory (fun a b c => 0 ≤ a * c ∧ |c| < |b| ∧ ∃ q : ℤ, a = q * b + c : ℚ → ℚ → ℚ → Prop) :=
  Repeats.not_closed closed

theorem torsion_free :
    ¬ Partial.TorsionFree (fun a b c => 0 ≤ a * c ∧ |c| < |b| ∧ ∃ q : ℤ, a = q * b + c : ℚ → ℚ → ℚ → Prop) :=
  Repeats.not_unital well_defined unital

theorem diassociative :
    ¬ Partial.Diassociative (fun a b c => 0 ≤ a * c ∧ |c| < |b| ∧ ∃ q : ℤ, a = q * b + c : ℚ → ℚ → ℚ → Prop) :=
  Repeats.not_flexible flexible

theorem functionally_complete :
    ¬ Partial.FunctionallyComplete (fun a b c => 0 ≤ a * c ∧ |c| < |b| ∧ ∃ q : ℤ, a = q * b + c : ℚ → ℚ → ℚ → Prop) :=
  Repeats.not_complete_of (z := 0) (b := 1) (fun v h => absurd ((abs_nonneg v).trans_lt h.2.1) (by simp)) one_ne_zero

theorem semisymmetric :
    ¬ Partial.Semisymmetric (fun a b c => 0 ≤ a * c ∧ |c| < |b| ∧ ∃ q : ℤ, a = q * b + c : ℚ → ℚ → ℚ → Prop) :=
  Partial.not_semisymmetric_of closed

theorem inverse_property :
    ¬ Partial.InverseProperty (fun a b c => 0 ≤ a * c ∧ |c| < |b| ∧ ∃ q : ℤ, a = q * b + c : ℚ → ℚ → ℚ → Prop) :=
  Partial.not_inverseProperty_of closed

theorem nilpotent :
    ¬ Partial.Nilpotent (fun a b c => 0 ≤ a * c ∧ |c| < |b| ∧ ∃ q : ℤ, a = q * b + c : ℚ → ℚ → ℚ → Prop) :=
  Partial.not_nilpotent_of closed

theorem solvable :
    ¬ Partial.Solvable (fun a b c => 0 ≤ a * c ∧ |c| < |b| ∧ ∃ q : ℤ, a = q * b + c : ℚ → ℚ → ℚ → Prop) :=
  Partial.not_solvable_of closed

theorem simple :
    ¬ Partial.Simple (fun a b c => 0 ≤ a * c ∧ |c| < |b| ∧ ∃ q : ℤ, a = q * b + c : ℚ → ℚ → ℚ → Prop) :=
  Partial.not_simple_of closed

theorem left_regular :
    ¬ Partial.LeftRegular (fun a b c => 0 ≤ a * c ∧ |c| < |b| ∧ ∃ q : ℤ, a = q * b + c : ℚ → ℚ → ℚ → Prop) :=
  LeftRegular.not_of well_defined (a := 1) (b := 2) (v := 1) (by norm_num) (by norm_num)

theorem radicable :
    ¬ Partial.Radicable (fun a b c => 0 ≤ a * c ∧ |c| < |b| ∧ ∃ q : ℤ, a = q * b + c : ℚ → ℚ → ℚ → Prop) :=
  Radicable.Parts.not_square (a := 1) fun x ⟨h, l, q, e⟩ => by
    -- 1 = (1 − q) x, and x is more than 1
    have k : ((1 - q : ℤ) : ℚ) * x = 1 := by push_cast; linarith
    have l : 1 < |x| := by simpa using l
    have m : |((1 - q : ℤ) : ℚ)| * |x| = 1 := by rw [← abs_mul, k, abs_one]
    rcases eq_or_ne (1 - q) 0 with z | z
    · rw [z] at k; norm_num at k
    · have : (1 : ℚ) ≤ |((1 - q : ℤ) : ℚ)| := by exact_mod_cast Int.one_le_abs z
      nlinarith

theorem rigid :
    ¬ Partial.Rigid (fun a b c => 0 ≤ a * c ∧ |c| < |b| ∧ ∃ q : ℤ, a = q * b + c : ℚ → ℚ → ℚ → Prop) :=
  Symmetries.not_rigid_part (-·) neg_neg (fun a b v ⟨p, l, q, e⟩ => ⟨by rwa [neg_mul_neg], by rwa [abs_neg, abs_neg], q, by rw [e]; ring⟩) (a := 1) (by norm_num)

end binary.rat.rem
