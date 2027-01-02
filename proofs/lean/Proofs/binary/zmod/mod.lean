import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Odbas.LeftRegular
import Odbas.NearMisses
import Odbas.Partial
import Odbas.Radicable
import Odbas.Repeats
import Odbas.Symmetries

/-! (ℤ/nℤ, mod) -/

namespace binary.zmod.mod
open Odbas
variable (n : ℕ) [NeZero n]
set_option linter.unusedSectionVars false

private theorem no : ∀ a c : ZMod 5, ¬ (fun a b c => b ≠ 0 ∧ ((a.val % b.val : ℕ) : ZMod 5) = c : ZMod 5 → ZMod 5 → ZMod 5 → Prop) a 0 c := by decide
private theorem o : (fun a b c => b ≠ 0 ∧ ((a.val % b.val : ℕ) : ZMod 5) = c : ZMod 5 → ZMod 5 → ZMod 5 → Prop) 1 1 0 := by decide
private theorem o0 : (fun a b c => b ≠ 0 ∧ ((a.val % b.val : ℕ) : ZMod 5) = c : ZMod 5 → ZMod 5 → ZMod 5 → Prop) 0 1 0 := by decide

theorem closed :
    ¬ ∀ (n : ℕ) [NeZero n], Partial.Closed (fun a b c => b ≠ 0 ∧ ((a.val % b.val : ℕ) : ZMod n) = c : ZMod n → ZMod n → ZMod n → Prop) :=
  fun h => Partial.not_closed no (h 5)

theorem closed_except :
    ∀ (n : ℕ) [NeZero n], Partial.Except.Closed (fun a b c => b ≠ 0 ∧ ((a.val % b.val : ℕ) : ZMod n) = c : ZMod n → ZMod n → ZMod n → Prop) 0 :=
  fun _ _ _ _ _ h => ⟨_, h, rfl⟩

theorem unital :
    ¬ ∀ (n : ℕ) [NeZero n], Partial.Unital (fun a b c => b ≠ 0 ∧ ((a.val % b.val : ℕ) : ZMod n) = c : ZMod n → ZMod n → ZMod n → Prop) :=
  fun h => Partial.unital_of_no_neutral (Partial.no_neutral no) (h 5)

theorem left_unital :
    ¬ ∀ (n : ℕ) [NeZero n], Partial.LeftUnital (fun a b c => b ≠ 0 ∧ ((a.val % b.val : ℕ) : ZMod n) = c : ZMod n → ZMod n → ZMod n → Prop) :=
  fun h => Partial.not_leftUnital no (h 5)

theorem right_unital :
    ¬ ∀ (n : ℕ) [NeZero n], Partial.RightUnital (fun a b c => b ≠ 0 ∧ ((a.val % b.val : ℕ) : ZMod n) = c : ZMod n → ZMod n → ZMod n → Prop) :=
  fun h => absurd (h 5) (by decide)

theorem inversible :
    ¬ ∀ (n : ℕ) [NeZero n], Partial.Inversible (fun a b c => b ≠ 0 ∧ ((a.val % b.val : ℕ) : ZMod n) = c : ZMod n → ZMod n → ZMod n → Prop) :=
  fun h => Partial.inversible_of_no_neutral (Partial.no_neutral no) (h 5)

theorem left_inversible :
    ¬ ∀ (n : ℕ) [NeZero n], Partial.LeftInversible (fun a b c => b ≠ 0 ∧ ((a.val % b.val : ℕ) : ZMod n) = c : ZMod n → ZMod n → ZMod n → Prop) :=
  fun h => Partial.leftInversible_of_no_neutral (Partial.no_neutral no) (h 5)

theorem right_inversible :
    ¬ ∀ (n : ℕ) [NeZero n], Partial.RightInversible (fun a b c => b ≠ 0 ∧ ((a.val % b.val : ℕ) : ZMod n) = c : ZMod n → ZMod n → ZMod n → Prop) :=
  fun h => Partial.rightInversible_of_no_neutral (Partial.no_neutral no) (h 5)

theorem weakly_inversible :
    ¬ ∀ (n : ℕ) [NeZero n], Partial.WeaklyInversible (fun a b c => b ≠ 0 ∧ ((a.val % b.val : ℕ) : ZMod n) = c : ZMod n → ZMod n → ZMod n → Prop) :=
  fun h => Partial.not_weaklyInversible no (h 5)

theorem regular :
    ¬ ∀ (n : ℕ) [NeZero n], Partial.Regular (fun a b c => b ≠ 0 ∧ ((a.val % b.val : ℕ) : ZMod n) = c : ZMod n → ZMod n → ZMod n → Prop) :=
  fun h => Partial.not_regular no (h 5)

theorem uniquely_regular :
    ¬ ∀ (n : ℕ) [NeZero n], Partial.UniquelyRegular (fun a b c => b ≠ 0 ∧ ((a.val % b.val : ℕ) : ZMod n) = c : ZMod n → ZMod n → ZMod n → Prop) :=
  fun h => Partial.not_uniquelyRegular no (h 5)

theorem left_cancellative :
    ¬ ∀ (n : ℕ) [NeZero n], Partial.LeftCancellative (fun a b c => b ≠ 0 ∧ ((a.val % b.val : ℕ) : ZMod n) = c : ZMod n → ZMod n → ZMod n → Prop) :=
  fun h => absurd (h 5 0 1 2 0) (by decide)

theorem right_cancellative :
    ¬ ∀ (n : ℕ) [NeZero n], Partial.RightCancellative (fun a b c => b ≠ 0 ∧ ((a.val % b.val : ℕ) : ZMod n) = c : ZMod n → ZMod n → ZMod n → Prop) :=
  fun h => absurd (h 5 1 0 1 0) (by decide)

theorem associative :
    ¬ ∀ (n : ℕ) [NeZero n], Partial.Associative (fun a b c => b ≠ 0 ∧ ((a.val % b.val : ℕ) : ZMod n) = c : ZMod n → ZMod n → ZMod n → Prop) :=
  fun h => absurd (h 5 0 1 1 0) (by decide)

theorem flexible :
    ¬ ∀ (n : ℕ) [NeZero n], Partial.Flexible (fun a b c => b ≠ 0 ∧ ((a.val % b.val : ℕ) : ZMod n) = c : ZMod n → ZMod n → ZMod n → Prop) :=
  fun h => absurd (h 5 1 1 0) (by decide)

theorem commutative :
    ¬ ∀ (n : ℕ) [NeZero n], Partial.Commutative (fun a b c => b ≠ 0 ∧ ((a.val % b.val : ℕ) : ZMod n) = c : ZMod n → ZMod n → ZMod n → Prop) :=
  fun h => Partial.not_commutative no o0 (h 5)

theorem centerless :
    ¬ ∀ (n : ℕ) [NeZero n], Partial.Centerless (fun a b c => b ≠ 0 ∧ ((a.val % b.val : ℕ) : ZMod n) = c : ZMod n → ZMod n → ZMod n → Prop) :=
  fun h => Partial.centerless_of_no_neutral (Partial.no_neutral no) (h 5)

theorem anticommutative :
    ¬ ∀ (n : ℕ) [NeZero n], Partial.Anticommutative (fun a b c => b ≠ 0 ∧ ((a.val % b.val : ℕ) : ZMod n) = c : ZMod n → ZMod n → ZMod n → Prop) :=
  fun h => Partial.anticommutative_of_no_neutral (Partial.no_neutral no) (h 5)

theorem left_anticommutative :
    ¬ ∀ (n : ℕ) [NeZero n], Partial.LeftAnticommutative (fun a b c => b ≠ 0 ∧ ((a.val % b.val : ℕ) : ZMod n) = c : ZMod n → ZMod n → ZMod n → Prop) :=
  fun h => Partial.leftAnticommutative_of_no_neutral (Partial.no_neutral no) (h 5)

theorem right_anticommutative :
    ¬ ∀ (n : ℕ) [NeZero n], Partial.RightAnticommutative (fun a b c => b ≠ 0 ∧ ((a.val % b.val : ℕ) : ZMod n) = c : ZMod n → ZMod n → ZMod n → Prop) :=
  fun h => Partial.rightAnticommutative_of_no_neutral (Partial.no_neutral no) (h 5)

theorem absorbant :
    ¬ ∀ (n : ℕ) [NeZero n], Partial.Absorbant (fun a b c => b ≠ 0 ∧ ((a.val % b.val : ℕ) : ZMod n) = c : ZMod n → ZMod n → ZMod n → Prop) :=
  fun h => Partial.not_absorbant no (h 5)

theorem left_absorbant :
    ¬ ∀ (n : ℕ) [NeZero n], Partial.LeftAbsorbant (fun a b c => b ≠ 0 ∧ ((a.val % b.val : ℕ) : ZMod n) = c : ZMod n → ZMod n → ZMod n → Prop) :=
  fun h => Partial.not_leftAbsorbant no (h 5)

theorem right_absorbant :
    ¬ ∀ (n : ℕ) [NeZero n], Partial.RightAbsorbant (fun a b c => b ≠ 0 ∧ ((a.val % b.val : ℕ) : ZMod n) = c : ZMod n → ZMod n → ZMod n → Prop) :=
  fun h => absurd (h 5) (by decide)

theorem idempotent :
    ¬ ∀ (n : ℕ) [NeZero n], Partial.Idempotent (fun a b c => b ≠ 0 ∧ ((a.val % b.val : ℕ) : ZMod n) = c : ZMod n → ZMod n → ZMod n → Prop) :=
  fun h => Partial.not_idempotent no (h 5)

theorem conservative :
    ¬ ∀ (n : ℕ) [NeZero n], Partial.Conservative (fun a b c => b ≠ 0 ∧ ((a.val % b.val : ℕ) : ZMod n) = c : ZMod n → ZMod n → ZMod n → Prop) :=
  fun h => Partial.not_conservative no (h 5)

theorem unipotent :
    ¬ ∀ (n : ℕ) [NeZero n], Partial.Unipotent (fun a b c => b ≠ 0 ∧ ((a.val % b.val : ℕ) : ZMod n) = c : ZMod n → ZMod n → ZMod n → Prop) :=
  fun h => Partial.not_unipotent no o (h 5)

theorem unipotent_where_defined :
    ∀ (n : ℕ) [NeZero n], Partial.WhereDefined.Unipotent (fun a b c => b ≠ 0 ∧ ((a.val % b.val : ℕ) : ZMod n) = c : ZMod n → ZMod n → ZMod n → Prop) :=
  fun _ _ a b _ _ ⟨_, e⟩ ⟨_, f⟩ => by
  rw [Nat.mod_self] at e f; exact e.symm.trans f

theorem periodic :
    ¬ ∀ (n : ℕ) [NeZero n], Partial.Periodic (fun a b c => b ≠ 0 ∧ ((a.val % b.val : ℕ) : ZMod n) = c : ZMod n → ZMod n → ZMod n → Prop) :=
  fun h => Partial.periodic_of_no_neutral (Partial.no_neutral no) (h 5)

theorem left_zeropotent :
    ¬ ∀ (n : ℕ) [NeZero n], Partial.LeftZeropotent (fun a b c => b ≠ 0 ∧ ((a.val % b.val : ℕ) : ZMod n) = c : ZMod n → ZMod n → ZMod n → Prop) :=
  fun h => absurd (h 5 1 0 0) (by decide)

theorem right_zeropotent :
    ¬ ∀ (n : ℕ) [NeZero n], Partial.RightZeropotent (fun a b c => b ≠ 0 ∧ ((a.val % b.val : ℕ) : ZMod n) = c : ZMod n → ZMod n → ZMod n → Prop) :=
  fun h => Partial.not_rightZeropotent no o (h 5)

theorem right_zeropotent_where_defined :
    ∀ (n : ℕ) [NeZero n], Partial.WhereDefined.RightZeropotent (fun a b c => b ≠ 0 ∧ ((a.val % b.val : ℕ) : ZMod n) = c : ZMod n → ZMod n → ZMod n → Prop) :=
  fun _ _ a b x v ⟨_, e⟩ ⟨_, f⟩ => by
  rw [Nat.mod_self, Nat.cast_zero] at e; subst e
  rw [ZMod.val_zero, Nat.zero_mod, Nat.cast_zero] at f; exact f.symm

theorem well_defined :
    Partial.WellDefined (fun a b c => b ≠ 0 ∧ ((a.val % b.val : ℕ) : ZMod n) = c : ZMod n → ZMod n → ZMod n → Prop) :=
  by
  rintro a b c d x y rfl rfl ⟨_, h⟩ ⟨_, g⟩; exact h.symm.trans g

theorem left_unar :
    ¬ ∀ (n : ℕ) [NeZero n], Partial.LeftUnar (fun a b c => b ≠ 0 ∧ ((a.val % b.val : ℕ) : ZMod n) = c : ZMod n → ZMod n → ZMod n → Prop) :=
  fun h => Partial.not_leftUnar no o (h 5)

theorem right_unar :
    ¬ ∀ (n : ℕ) [NeZero n], Partial.RightUnar (fun a b c => b ≠ 0 ∧ ((a.val % b.val : ℕ) : ZMod n) = c : ZMod n → ZMod n → ZMod n → Prop) :=
  fun h => absurd (h 5 2 0 1 0) (by decide)

theorem left_zero :
    ¬ ∀ (n : ℕ) [NeZero n], Partial.LeftZero (fun a b c => b ≠ 0 ∧ ((a.val % b.val : ℕ) : ZMod n) = c : ZMod n → ZMod n → ZMod n → Prop) :=
  fun h => Partial.not_leftZero no (h 5)

theorem right_zero :
    ¬ ∀ (n : ℕ) [NeZero n], Partial.RightZero (fun a b c => b ≠ 0 ∧ ((a.val % b.val : ℕ) : ZMod n) = c : ZMod n → ZMod n → ZMod n → Prop) :=
  fun h => Partial.not_rightZero no (h 5)

theorem left_autodistributive :
    ¬ ∀ (n : ℕ) [NeZero n], Partial.LeftAutodistributive (fun a b c => b ≠ 0 ∧ ((a.val % b.val : ℕ) : ZMod n) = c : ZMod n → ZMod n → ZMod n → Prop) :=
  fun h => absurd (h 5 0 1 2 0) (by decide)

theorem right_autodistributive :
    ¬ ∀ (n : ℕ) [NeZero n], Partial.RightAutodistributive (fun a b c => b ≠ 0 ∧ ((a.val % b.val : ℕ) : ZMod n) = c : ZMod n → ZMod n → ZMod n → Prop) :=
  fun h => absurd (h 5 1 0 1 0) (by decide)

theorem power_associative :
    ¬ ∀ (n : ℕ) [NeZero n], Partial.PowerAssociative (fun a b c => b ≠ 0 ∧ ((a.val % b.val : ℕ) : ZMod n) = c : ZMod n → ZMod n → ZMod n → Prop) :=
  fun h => absurd (h 5 1 0 1 0) (by simp only [Partial.Power]; decide)

theorem moufang :
    ¬ ∀ (n : ℕ) [NeZero n], Partial.Moufang (fun a b c => b ≠ 0 ∧ ((a.val % b.val : ℕ) : ZMod n) = c : ZMod n → ZMod n → ZMod n → Prop) :=
  fun h => absurd (h 5 1 1 1 0) (by decide)

theorem left_alternative :
    ¬ ∀ (n : ℕ) [NeZero n], Partial.LeftAlternative (fun a b c => b ≠ 0 ∧ ((a.val % b.val : ℕ) : ZMod n) = c : ZMod n → ZMod n → ZMod n → Prop) :=
  fun h => absurd (h 5 1 1 0) (by decide)

theorem right_alternative :
    ¬ ∀ (n : ℕ) [NeZero n], Partial.RightAlternative (fun a b c => b ≠ 0 ∧ ((a.val % b.val : ℕ) : ZMod n) = c : ZMod n → ZMod n → ZMod n → Prop) :=
  fun h => absurd (h 5 1 0 0) (by decide)

theorem left_semimedial :
    ¬ ∀ (n : ℕ) [NeZero n], Partial.LeftSemimedial (fun a b c => b ≠ 0 ∧ ((a.val % b.val : ℕ) : ZMod n) = c : ZMod n → ZMod n → ZMod n → Prop) :=
  fun h => absurd (h 5 1 2 2 0) (by decide)

theorem right_semimedial :
    ¬ ∀ (n : ℕ) [NeZero n], Partial.RightSemimedial (fun a b c => b ≠ 0 ∧ ((a.val % b.val : ℕ) : ZMod n) = c : ZMod n → ZMod n → ZMod n → Prop) :=
  fun h => absurd (h 5 2 0 1 0) (by decide)

theorem medial :
    ¬ ∀ (n : ℕ) [NeZero n], Partial.Medial (fun a b c => b ≠ 0 ∧ ((a.val % b.val : ℕ) : ZMod n) = c : ZMod n → ZMod n → ZMod n → Prop) :=
  fun h => absurd (h 5 0 1 2 2 0) (by decide)

theorem jordan_identity :
    Partial.JordanIdentity (fun a b c => b ≠ 0 ∧ ((a.val % b.val : ℕ) : ZMod n) = c : ZMod n → ZMod n → ZMod n → Prop) :=
  fun a b v => by
  -- a mod a is 0, so neither side is ever defined
  constructor
  · rintro ⟨x, y, _, ⟨_, rfl⟩, ⟨h, _⟩⟩; simp at h
  · rintro ⟨x, y, ⟨_, rfl⟩, ⟨h, _⟩, _⟩; simp at h

theorem central :
    ¬ ∀ (n : ℕ) [NeZero n], Partial.Central (fun a b c => b ≠ 0 ∧ ((a.val % b.val : ℕ) : ZMod n) = c : ZMod n → ZMod n → ZMod n → Prop) :=
  fun h => Partial.not_central no (h 5)

theorem left_divisible :
    ¬ ∀ (n : ℕ) [NeZero n], Partial.LeftDivisible (fun a b c => b ≠ 0 ∧ ((a.val % b.val : ℕ) : ZMod n) = c : ZMod n → ZMod n → ZMod n → Prop) :=
  fun h => Partial.not_leftDivisible no (h 5)

theorem right_divisible :
    ¬ ∀ (n : ℕ) [NeZero n], Partial.RightDivisible (fun a b c => b ≠ 0 ∧ ((a.val % b.val : ℕ) : ZMod n) = c : ZMod n → ZMod n → ZMod n → Prop) :=
  fun h => absurd (h 5) (by decide)

theorem left_involutory :
    ¬ ∀ (n : ℕ) [NeZero n], Partial.LeftInvolutory (fun a b c => b ≠ 0 ∧ ((a.val % b.val : ℕ) : ZMod n) = c : ZMod n → ZMod n → ZMod n → Prop) :=
  fun h => closed fun n _ => by
    have := h n
    exact fun a b => (this a b).imp fun _ k => k.1

theorem torsion_free :
    ¬ ∀ (n : ℕ) [NeZero n], Partial.TorsionFree (fun a b c => b ≠ 0 ∧ ((a.val % b.val : ℕ) : ZMod n) = c : ZMod n → ZMod n → ZMod n → Prop) :=
  fun h => unital fun n _ => by
    have := h n
    exact Classical.not_not.mp fun u => Repeats.not_unital (well_defined n) u this

theorem diassociative :
    ¬ ∀ (n : ℕ) [NeZero n], Partial.Diassociative (fun a b c => b ≠ 0 ∧ ((a.val % b.val : ℕ) : ZMod n) = c : ZMod n → ZMod n → ZMod n → Prop) :=
  fun h => flexible fun n _ => by
    have := h n
    exact Classical.not_not.mp fun u => Repeats.not_flexible u this

theorem functionally_complete :
    ¬ ∀ (n : ℕ) [NeZero n], Partial.FunctionallyComplete (fun a b c => b ≠ 0 ∧ ((a.val % b.val : ℕ) : ZMod n) = c : ZMod n → ZMod n → ZMod n → Prop) :=
  fun h => Repeats.not_complete_of (S := ZMod 2) (z := 0) (b := 1) (fun _ h => absurd rfl h.1) (by decide) (h 2)

theorem semisymmetric :
    ¬ ∀ (n : ℕ) [NeZero n], Partial.Semisymmetric (fun a b c => b ≠ 0 ∧ ((a.val % b.val : ℕ) : ZMod n) = c : ZMod n → ZMod n → ZMod n → Prop) :=
  fun h => closed fun n _ => by
    obtain h := h n
    exact Classical.byContradiction fun n => Partial.not_semisymmetric_of n h

theorem inverse_property :
    ¬ ∀ (n : ℕ) [NeZero n], Partial.InverseProperty (fun a b c => b ≠ 0 ∧ ((a.val % b.val : ℕ) : ZMod n) = c : ZMod n → ZMod n → ZMod n → Prop) :=
  fun h => closed fun n _ => by
    obtain h := h n
    exact Classical.byContradiction fun n => Partial.not_inverseProperty_of n h

theorem nilpotent :
    ¬ ∀ (n : ℕ) [NeZero n], Partial.Nilpotent (fun a b c => b ≠ 0 ∧ ((a.val % b.val : ℕ) : ZMod n) = c : ZMod n → ZMod n → ZMod n → Prop) :=
  fun h => closed fun n _ => by
    obtain h := h n
    exact Classical.byContradiction fun n => Partial.not_nilpotent_of n h

theorem solvable :
    ¬ ∀ (n : ℕ) [NeZero n], Partial.Solvable (fun a b c => b ≠ 0 ∧ ((a.val % b.val : ℕ) : ZMod n) = c : ZMod n → ZMod n → ZMod n → Prop) :=
  fun h => closed fun n _ => by
    obtain h := h n
    exact Classical.byContradiction fun n => Partial.not_solvable_of n h

theorem simple :
    ¬ ∀ (n : ℕ) [NeZero n], Partial.Simple (fun a b c => b ≠ 0 ∧ ((a.val % b.val : ℕ) : ZMod n) = c : ZMod n → ZMod n → ZMod n → Prop) :=
  fun h => closed fun n _ => by
    obtain h := h n
    exact Classical.byContradiction fun n => Partial.not_simple_of n h

theorem left_regular :
    ¬ ∀ (n : ℕ) [NeZero n], Partial.LeftRegular (fun a b c => b ≠ 0 ∧ ((a.val % b.val : ℕ) : ZMod n) = c : ZMod n → ZMod n → ZMod n → Prop) :=
  fun h => by
  exact LeftRegular.not_of (well_defined 5) (a := 1) (b := 2) (v := 1) (by decide) (by decide) (h 5)

theorem radicable :
    ¬ ∀ (n : ℕ) [NeZero n], Partial.Radicable (fun a b c => b ≠ 0 ∧ ((a.val % b.val : ℕ) : ZMod n) = c : ZMod n → ZMod n → ZMod n → Prop) :=
  fun h => Radicable.Parts.not_square (a := (1 : ZMod 2)) (by decide) (h 2)

theorem rigid :
    ∀ (n : ℕ) [NeZero n], Partial.Rigid (fun a b c => b ≠ 0 ∧ ((a.val % b.val : ℕ) : ZMod n) = c : ZMod n → ZMod n → ZMod n → Prop) :=
  fun _ _ => Symmetries.residues_mod

end binary.zmod.mod
