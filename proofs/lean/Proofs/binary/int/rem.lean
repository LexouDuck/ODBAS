import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Odbas.LeftRegular
import Odbas.NearMisses
import Odbas.Radicable
import Odbas.Remainders
import Odbas.Repeats
import Odbas.Symmetries

/-! (ℤ, rem) -/

namespace binary.int.rem
open Odbas

private theorem small :
    Remainders.Small (fun a b c => b ≠ 0 ∧ a.tmod b = c : Int → Int → Int → Prop) where
  distinct := by decide
  no _ _ h := h.1 rfl
  zero b _ h := h.2.symm.trans (Int.zero_tmod b)
  self a _ h := h.2.symm.trans Int.tmod_self
  zero_one c := by simp [eq_comm]
  zero_two c := by simp [eq_comm]
  one_one c := by simp [eq_comm]
  one_two c := by simp [eq_comm]
  two_one c := by simp [eq_comm]
  two_two c := by simp [eq_comm]

theorem closed : ¬ Partial.Closed (fun a b c => b ≠ 0 ∧ a.tmod b = c : Int → Int → Int → Prop) :=
  Partial.not_closed small.no

theorem closed_except :
    Partial.Except.Closed (fun a b c => b ≠ 0 ∧ a.tmod b = c : Int → Int → Int → Prop) 0 :=
  fun _ _ _ h => ⟨_, h, rfl⟩

theorem unital : ¬ Partial.Unital (fun a b c => b ≠ 0 ∧ a.tmod b = c : Int → Int → Int → Prop) :=
  Partial.unital_of_no_neutral (Partial.no_neutral small.no)

theorem left_unital :
    ¬ Partial.LeftUnital (fun a b c => b ≠ 0 ∧ a.tmod b = c : Int → Int → Int → Prop) :=
  Partial.not_leftUnital small.no

theorem right_unital :
    ¬ Partial.RightUnital (fun a b c => b ≠ 0 ∧ a.tmod b = c : Int → Int → Int → Prop) :=
  Remainders.not_rightUnital small

theorem inversible :
    ¬ Partial.Inversible (fun a b c => b ≠ 0 ∧ a.tmod b = c : Int → Int → Int → Prop) :=
  Partial.inversible_of_no_neutral (Partial.no_neutral small.no)

theorem left_inversible :
    ¬ Partial.LeftInversible (fun a b c => b ≠ 0 ∧ a.tmod b = c : Int → Int → Int → Prop) :=
  Partial.leftInversible_of_no_neutral (Partial.no_neutral small.no)

theorem right_inversible :
    ¬ Partial.RightInversible (fun a b c => b ≠ 0 ∧ a.tmod b = c : Int → Int → Int → Prop) :=
  Partial.rightInversible_of_no_neutral (Partial.no_neutral small.no)

theorem weakly_inversible :
    ¬ Partial.WeaklyInversible (fun a b c => b ≠ 0 ∧ a.tmod b = c : Int → Int → Int → Prop) :=
  Partial.not_weaklyInversible small.no

theorem regular :
    ¬ Partial.Regular (fun a b c => b ≠ 0 ∧ a.tmod b = c : Int → Int → Int → Prop) :=
  Partial.not_regular small.no

theorem uniquely_regular :
    ¬ Partial.UniquelyRegular (fun a b c => b ≠ 0 ∧ a.tmod b = c : Int → Int → Int → Prop) :=
  Partial.not_uniquelyRegular small.no

theorem left_cancellative :
    ¬ Partial.LeftCancellative (fun a b c => b ≠ 0 ∧ a.tmod b = c : Int → Int → Int → Prop) :=
  Remainders.not_leftCancellative small

theorem right_cancellative :
    ¬ Partial.RightCancellative (fun a b c => b ≠ 0 ∧ a.tmod b = c : Int → Int → Int → Prop) :=
  Remainders.not_rightCancellative small

theorem associative :
    ¬ Partial.Associative (fun a b c => b ≠ 0 ∧ a.tmod b = c : Int → Int → Int → Prop) :=
  Remainders.not_associative small

theorem flexible :
    ¬ Partial.Flexible (fun a b c => b ≠ 0 ∧ a.tmod b = c : Int → Int → Int → Prop) :=
  Remainders.not_flexible small

theorem commutative :
    ¬ Partial.Commutative (fun a b c => b ≠ 0 ∧ a.tmod b = c : Int → Int → Int → Prop) :=
  Partial.not_commutative small.no ((small.zero_one _).mpr rfl)

theorem centerless :
    ¬ Partial.Centerless (fun a b c => b ≠ 0 ∧ a.tmod b = c : Int → Int → Int → Prop) :=
  Partial.centerless_of_no_neutral (Partial.no_neutral small.no)

theorem anticommutative :
    ¬ Partial.Anticommutative (fun a b c => b ≠ 0 ∧ a.tmod b = c : Int → Int → Int → Prop) :=
  Partial.anticommutative_of_no_neutral (Partial.no_neutral small.no)

theorem left_anticommutative :
    ¬ Partial.LeftAnticommutative (fun a b c => b ≠ 0 ∧ a.tmod b = c : Int → Int → Int → Prop) :=
  Partial.leftAnticommutative_of_no_neutral (Partial.no_neutral small.no)

theorem right_anticommutative :
    ¬ Partial.RightAnticommutative (fun a b c => b ≠ 0 ∧ a.tmod b = c : Int → Int → Int → Prop) :=
  Partial.rightAnticommutative_of_no_neutral (Partial.no_neutral small.no)

theorem absorbant :
    ¬ Partial.Absorbant (fun a b c => b ≠ 0 ∧ a.tmod b = c : Int → Int → Int → Prop) :=
  Partial.not_absorbant small.no

theorem left_absorbant :
    ¬ Partial.LeftAbsorbant (fun a b c => b ≠ 0 ∧ a.tmod b = c : Int → Int → Int → Prop) :=
  Partial.not_leftAbsorbant small.no

theorem left_absorbant_where_defined :
    Partial.WhereDefined.LeftAbsorbant (fun a b c => b ≠ 0 ∧ a.tmod b = c : Int → Int → Int → Prop) :=
  Remainders.leftAbsorbant small

theorem right_absorbant :
    ¬ Partial.RightAbsorbant (fun a b c => b ≠ 0 ∧ a.tmod b = c : Int → Int → Int → Prop) :=
  Remainders.not_rightAbsorbant small

theorem idempotent :
    ¬ Partial.Idempotent (fun a b c => b ≠ 0 ∧ a.tmod b = c : Int → Int → Int → Prop) :=
  Partial.not_idempotent small.no

theorem conservative :
    ¬ Partial.Conservative (fun a b c => b ≠ 0 ∧ a.tmod b = c : Int → Int → Int → Prop) :=
  Partial.not_conservative small.no

theorem unipotent :
    ¬ Partial.Unipotent (fun a b c => b ≠ 0 ∧ a.tmod b = c : Int → Int → Int → Prop) :=
  Partial.not_unipotent small.no ((small.one_one _).mpr rfl)

theorem unipotent_where_defined :
    Partial.WhereDefined.Unipotent (fun a b c => b ≠ 0 ∧ a.tmod b = c : Int → Int → Int → Prop) :=
  Remainders.unipotent small

theorem periodic :
    ¬ Partial.Periodic (fun a b c => b ≠ 0 ∧ a.tmod b = c : Int → Int → Int → Prop) :=
  Partial.periodic_of_no_neutral (Partial.no_neutral small.no)

theorem left_zeropotent :
    ¬ Partial.LeftZeropotent (fun a b c => b ≠ 0 ∧ a.tmod b = c : Int → Int → Int → Prop) :=
  Remainders.not_leftZeropotent small

theorem right_zeropotent :
    ¬ Partial.RightZeropotent (fun a b c => b ≠ 0 ∧ a.tmod b = c : Int → Int → Int → Prop) :=
  Partial.not_rightZeropotent small.no ((small.one_one _).mpr rfl)

theorem right_zeropotent_where_defined :
    Partial.WhereDefined.RightZeropotent (fun a b c => b ≠ 0 ∧ a.tmod b = c : Int → Int → Int → Prop) :=
  Remainders.rightZeropotent small

theorem well_defined :
    Partial.WellDefined (fun a b c => b ≠ 0 ∧ a.tmod b = c : Int → Int → Int → Prop) := by
  rintro a b c d x y rfl rfl ⟨_, h⟩ ⟨_, g⟩; exact h.symm.trans g

theorem left_unar :
    ¬ Partial.LeftUnar (fun a b c => b ≠ 0 ∧ a.tmod b = c : Int → Int → Int → Prop) :=
  Partial.not_leftUnar small.no ((small.one_two _).mpr rfl)

theorem right_unar :
    ¬ Partial.RightUnar (fun a b c => b ≠ 0 ∧ a.tmod b = c : Int → Int → Int → Prop) :=
  Remainders.not_rightUnar small

theorem left_zero :
    ¬ Partial.LeftZero (fun a b c => b ≠ 0 ∧ a.tmod b = c : Int → Int → Int → Prop) :=
  Partial.not_leftZero small.no

theorem right_zero :
    ¬ Partial.RightZero (fun a b c => b ≠ 0 ∧ a.tmod b = c : Int → Int → Int → Prop) :=
  Partial.not_rightZero small.no

theorem left_autodistributive :
    ¬ Partial.LeftAutodistributive (fun a b c => b ≠ 0 ∧ a.tmod b = c : Int → Int → Int → Prop) :=
  Remainders.not_leftAutodistributive small

theorem right_autodistributive :
    ¬ Partial.RightAutodistributive (fun a b c => b ≠ 0 ∧ a.tmod b = c : Int → Int → Int → Prop) :=
  Remainders.not_rightAutodistributive small

theorem power_associative :
    ¬ Partial.PowerAssociative (fun a b c => b ≠ 0 ∧ a.tmod b = c : Int → Int → Int → Prop) :=
  Remainders.not_powerAssociative small

theorem moufang :
    ¬ Partial.Moufang (fun a b c => b ≠ 0 ∧ a.tmod b = c : Int → Int → Int → Prop) :=
  Remainders.not_moufang small

theorem left_alternative :
    ¬ Partial.LeftAlternative (fun a b c => b ≠ 0 ∧ a.tmod b = c : Int → Int → Int → Prop) :=
  Remainders.not_leftAlternative small

theorem right_alternative :
    ¬ Partial.RightAlternative (fun a b c => b ≠ 0 ∧ a.tmod b = c : Int → Int → Int → Prop) :=
  Remainders.not_rightAlternative small

theorem left_semimedial :
    ¬ Partial.LeftSemimedial (fun a b c => b ≠ 0 ∧ a.tmod b = c : Int → Int → Int → Prop) :=
  Remainders.not_leftSemimedial small

theorem right_semimedial :
    ¬ Partial.RightSemimedial (fun a b c => b ≠ 0 ∧ a.tmod b = c : Int → Int → Int → Prop) :=
  Remainders.not_rightSemimedial small

theorem medial : ¬ Partial.Medial (fun a b c => b ≠ 0 ∧ a.tmod b = c : Int → Int → Int → Prop) :=
  Remainders.not_medial small

theorem jordan_identity :
    Partial.JordanIdentity (fun a b c => b ≠ 0 ∧ a.tmod b = c : Int → Int → Int → Prop) :=
  Remainders.jordanIdentity small

theorem central :
    ¬ Partial.Central (fun a b c => b ≠ 0 ∧ a.tmod b = c : Int → Int → Int → Prop) :=
  Partial.not_central small.no

theorem left_divisible :
    ¬ Partial.LeftDivisible (fun a b c => b ≠ 0 ∧ a.tmod b = c : Int → Int → Int → Prop) :=
  Partial.not_leftDivisible small.no

theorem right_divisible :
    ¬ Partial.RightDivisible (fun a b c => b ≠ 0 ∧ a.tmod b = c : Int → Int → Int → Prop) :=
  Remainders.not_rightDivisible small

theorem left_involutory :
    ¬ Partial.LeftInvolutory (fun a b c => b ≠ 0 ∧ a.tmod b = c : Int → Int → Int → Prop) :=
  Repeats.not_closed closed

theorem torsion_free :
    ¬ Partial.TorsionFree (fun a b c => b ≠ 0 ∧ a.tmod b = c : Int → Int → Int → Prop) :=
  Repeats.not_unital well_defined unital

theorem diassociative :
    ¬ Partial.Diassociative (fun a b c => b ≠ 0 ∧ a.tmod b = c : Int → Int → Int → Prop) :=
  Repeats.not_flexible flexible

theorem functionally_complete :
    ¬ Partial.FunctionallyComplete (fun a b c => b ≠ 0 ∧ a.tmod b = c : Int → Int → Int → Prop) :=
  Repeats.not_complete_of (z := 0) (b := 1) (fun _ h => absurd rfl h.1) (by decide)

theorem semisymmetric :
    ¬ Partial.Semisymmetric (fun a b c => b ≠ 0 ∧ a.tmod b = c : Int → Int → Int → Prop) :=
  Partial.not_semisymmetric_of closed

theorem inverse_property :
    ¬ Partial.InverseProperty (fun a b c => b ≠ 0 ∧ a.tmod b = c : Int → Int → Int → Prop) :=
  Partial.not_inverseProperty_of closed

theorem nilpotent : ¬ Partial.Nilpotent (fun a b c => b ≠ 0 ∧ a.tmod b = c : Int → Int → Int → Prop) :=
  Partial.not_nilpotent_of closed

theorem solvable : ¬ Partial.Solvable (fun a b c => b ≠ 0 ∧ a.tmod b = c : Int → Int → Int → Prop) :=
  Partial.not_solvable_of closed

theorem simple : ¬ Partial.Simple (fun a b c => b ≠ 0 ∧ a.tmod b = c : Int → Int → Int → Prop) :=
  Partial.not_simple_of closed

theorem left_regular :
    ¬ Partial.LeftRegular (fun a b c => b ≠ 0 ∧ a.tmod b = c : Int → Int → Int → Prop) :=
  LeftRegular.not_of well_defined (a := 1) (b := 2) (v := 1) (by norm_num) (by norm_num)

theorem radicable : ¬ Partial.Radicable (fun a b c => b ≠ 0 ∧ a.tmod b = c : Int → Int → Int → Prop) :=
  Radicable.Parts.not_square (a := 1) fun x ⟨_, e⟩ => by norm_num at e

theorem rigid : ¬ Partial.Rigid (fun a b c => b ≠ 0 ∧ a.tmod b = c : Int → Int → Int → Prop) :=
  Symmetries.not_rigid_part (-·) Int.neg_neg (fun a b v ⟨n, e⟩ => ⟨Int.neg_ne_zero.mpr n, by rw [Int.tmod_neg, Int.neg_tmod, e]⟩) (a := 1) (by decide)

end binary.int.rem
