import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Odbas.LeftRegular
import Odbas.NearMisses
import Odbas.Partial
import Odbas.Radicable
import Odbas.Repeats
import Odbas.Symmetries

/-! (𝔽ₚ, mod) -/

namespace binary.fp.mod
open Odbas
variable (p : ℕ) [Fact p.Prime]
set_option linter.unusedSectionVars false

private instance : Fact (Nat.Prime 5) := ⟨by decide⟩
private theorem no : ∀ a c : ZMod 5, ¬ (fun a b c => b ≠ 0 ∧ ((a.val % b.val : ℕ) : ZMod 5) = c : ZMod 5 → ZMod 5 → ZMod 5 → Prop) a 0 c := by decide
private theorem o : (fun a b c => b ≠ 0 ∧ ((a.val % b.val : ℕ) : ZMod 5) = c : ZMod 5 → ZMod 5 → ZMod 5 → Prop) 1 1 0 := by decide
private theorem o0 : (fun a b c => b ≠ 0 ∧ ((a.val % b.val : ℕ) : ZMod 5) = c : ZMod 5 → ZMod 5 → ZMod 5 → Prop) 0 1 0 := by decide

theorem closed :
    ¬ ∀ (p : ℕ) [Fact p.Prime], Partial.Closed (fun a b c => b ≠ 0 ∧ ((a.val % b.val : ℕ) : ZMod p) = c : ZMod p → ZMod p → ZMod p → Prop) :=
  fun h => Partial.not_closed no (h 5)

theorem closed_except :
    ∀ (p : ℕ) [Fact p.Prime], Partial.Except.Closed (fun a b c => b ≠ 0 ∧ ((a.val % b.val : ℕ) : ZMod p) = c : ZMod p → ZMod p → ZMod p → Prop) 0 :=
  fun _ _ _ _ _ h => ⟨_, h, rfl⟩

theorem unital :
    ¬ ∀ (p : ℕ) [Fact p.Prime], Partial.Unital (fun a b c => b ≠ 0 ∧ ((a.val % b.val : ℕ) : ZMod p) = c : ZMod p → ZMod p → ZMod p → Prop) :=
  fun h => Partial.unital_of_no_neutral (Partial.no_neutral no) (h 5)

theorem left_unital :
    ¬ ∀ (p : ℕ) [Fact p.Prime], Partial.LeftUnital (fun a b c => b ≠ 0 ∧ ((a.val % b.val : ℕ) : ZMod p) = c : ZMod p → ZMod p → ZMod p → Prop) :=
  fun h => Partial.not_leftUnital no (h 5)

theorem right_unital :
    ¬ ∀ (p : ℕ) [Fact p.Prime], Partial.RightUnital (fun a b c => b ≠ 0 ∧ ((a.val % b.val : ℕ) : ZMod p) = c : ZMod p → ZMod p → ZMod p → Prop) :=
  fun h => absurd (h 5) (by decide)

theorem inversible :
    ¬ ∀ (p : ℕ) [Fact p.Prime], Partial.Inversible (fun a b c => b ≠ 0 ∧ ((a.val % b.val : ℕ) : ZMod p) = c : ZMod p → ZMod p → ZMod p → Prop) :=
  fun h => Partial.inversible_of_no_neutral (Partial.no_neutral no) (h 5)

theorem left_inversible :
    ¬ ∀ (p : ℕ) [Fact p.Prime], Partial.LeftInversible (fun a b c => b ≠ 0 ∧ ((a.val % b.val : ℕ) : ZMod p) = c : ZMod p → ZMod p → ZMod p → Prop) :=
  fun h => Partial.leftInversible_of_no_neutral (Partial.no_neutral no) (h 5)

theorem right_inversible :
    ¬ ∀ (p : ℕ) [Fact p.Prime], Partial.RightInversible (fun a b c => b ≠ 0 ∧ ((a.val % b.val : ℕ) : ZMod p) = c : ZMod p → ZMod p → ZMod p → Prop) :=
  fun h => Partial.rightInversible_of_no_neutral (Partial.no_neutral no) (h 5)

theorem weakly_inversible :
    ¬ ∀ (p : ℕ) [Fact p.Prime], Partial.WeaklyInversible (fun a b c => b ≠ 0 ∧ ((a.val % b.val : ℕ) : ZMod p) = c : ZMod p → ZMod p → ZMod p → Prop) :=
  fun h => Partial.not_weaklyInversible no (h 5)

theorem regular :
    ¬ ∀ (p : ℕ) [Fact p.Prime], Partial.Regular (fun a b c => b ≠ 0 ∧ ((a.val % b.val : ℕ) : ZMod p) = c : ZMod p → ZMod p → ZMod p → Prop) :=
  fun h => Partial.not_regular no (h 5)

theorem uniquely_regular :
    ¬ ∀ (p : ℕ) [Fact p.Prime], Partial.UniquelyRegular (fun a b c => b ≠ 0 ∧ ((a.val % b.val : ℕ) : ZMod p) = c : ZMod p → ZMod p → ZMod p → Prop) :=
  fun h => Partial.not_uniquelyRegular no (h 5)

theorem left_cancellative :
    ¬ ∀ (p : ℕ) [Fact p.Prime], Partial.LeftCancellative (fun a b c => b ≠ 0 ∧ ((a.val % b.val : ℕ) : ZMod p) = c : ZMod p → ZMod p → ZMod p → Prop) :=
  fun h => absurd (h 5 0 1 2 0) (by decide)

theorem right_cancellative :
    ¬ ∀ (p : ℕ) [Fact p.Prime], Partial.RightCancellative (fun a b c => b ≠ 0 ∧ ((a.val % b.val : ℕ) : ZMod p) = c : ZMod p → ZMod p → ZMod p → Prop) :=
  fun h => absurd (h 5 1 0 1 0) (by decide)

theorem associative :
    ¬ ∀ (p : ℕ) [Fact p.Prime], Partial.Associative (fun a b c => b ≠ 0 ∧ ((a.val % b.val : ℕ) : ZMod p) = c : ZMod p → ZMod p → ZMod p → Prop) :=
  fun h => absurd (h 5 0 1 1 0) (by decide)

theorem flexible :
    ¬ ∀ (p : ℕ) [Fact p.Prime], Partial.Flexible (fun a b c => b ≠ 0 ∧ ((a.val % b.val : ℕ) : ZMod p) = c : ZMod p → ZMod p → ZMod p → Prop) :=
  fun h => absurd (h 5 1 1 0) (by decide)

theorem commutative :
    ¬ ∀ (p : ℕ) [Fact p.Prime], Partial.Commutative (fun a b c => b ≠ 0 ∧ ((a.val % b.val : ℕ) : ZMod p) = c : ZMod p → ZMod p → ZMod p → Prop) :=
  fun h => Partial.not_commutative no o0 (h 5)

theorem centerless :
    ¬ ∀ (p : ℕ) [Fact p.Prime], Partial.Centerless (fun a b c => b ≠ 0 ∧ ((a.val % b.val : ℕ) : ZMod p) = c : ZMod p → ZMod p → ZMod p → Prop) :=
  fun h => Partial.centerless_of_no_neutral (Partial.no_neutral no) (h 5)

theorem anticommutative :
    ¬ ∀ (p : ℕ) [Fact p.Prime], Partial.Anticommutative (fun a b c => b ≠ 0 ∧ ((a.val % b.val : ℕ) : ZMod p) = c : ZMod p → ZMod p → ZMod p → Prop) :=
  fun h => Partial.anticommutative_of_no_neutral (Partial.no_neutral no) (h 5)

theorem left_anticommutative :
    ¬ ∀ (p : ℕ) [Fact p.Prime], Partial.LeftAnticommutative (fun a b c => b ≠ 0 ∧ ((a.val % b.val : ℕ) : ZMod p) = c : ZMod p → ZMod p → ZMod p → Prop) :=
  fun h => Partial.leftAnticommutative_of_no_neutral (Partial.no_neutral no) (h 5)

theorem right_anticommutative :
    ¬ ∀ (p : ℕ) [Fact p.Prime], Partial.RightAnticommutative (fun a b c => b ≠ 0 ∧ ((a.val % b.val : ℕ) : ZMod p) = c : ZMod p → ZMod p → ZMod p → Prop) :=
  fun h => Partial.rightAnticommutative_of_no_neutral (Partial.no_neutral no) (h 5)

theorem absorbant :
    ¬ ∀ (p : ℕ) [Fact p.Prime], Partial.Absorbant (fun a b c => b ≠ 0 ∧ ((a.val % b.val : ℕ) : ZMod p) = c : ZMod p → ZMod p → ZMod p → Prop) :=
  fun h => Partial.not_absorbant no (h 5)

theorem left_absorbant :
    ¬ ∀ (p : ℕ) [Fact p.Prime], Partial.LeftAbsorbant (fun a b c => b ≠ 0 ∧ ((a.val % b.val : ℕ) : ZMod p) = c : ZMod p → ZMod p → ZMod p → Prop) :=
  fun h => Partial.not_leftAbsorbant no (h 5)

theorem left_absorbant_where_defined :
    ∀ (p : ℕ) [Fact p.Prime], Partial.WhereDefined.LeftAbsorbant (fun a b c => b ≠ 0 ∧ ((a.val % b.val : ℕ) : ZMod p) = c : ZMod p → ZMod p → ZMod p → Prop) :=
  fun _ _ => ⟨0, ⟨1, 0, one_ne_zero, by simp⟩, fun a v ⟨_, f⟩ => by
  rw [ZMod.val_zero, Nat.zero_mod, Nat.cast_zero] at f; exact f.symm⟩

theorem right_absorbant :
    ¬ ∀ (p : ℕ) [Fact p.Prime], Partial.RightAbsorbant (fun a b c => b ≠ 0 ∧ ((a.val % b.val : ℕ) : ZMod p) = c : ZMod p → ZMod p → ZMod p → Prop) :=
  fun h => absurd (h 5) (by decide)

theorem idempotent :
    ¬ ∀ (p : ℕ) [Fact p.Prime], Partial.Idempotent (fun a b c => b ≠ 0 ∧ ((a.val % b.val : ℕ) : ZMod p) = c : ZMod p → ZMod p → ZMod p → Prop) :=
  fun h => Partial.not_idempotent no (h 5)

theorem conservative :
    ¬ ∀ (p : ℕ) [Fact p.Prime], Partial.Conservative (fun a b c => b ≠ 0 ∧ ((a.val % b.val : ℕ) : ZMod p) = c : ZMod p → ZMod p → ZMod p → Prop) :=
  fun h => Partial.not_conservative no (h 5)

theorem unipotent :
    ¬ ∀ (p : ℕ) [Fact p.Prime], Partial.Unipotent (fun a b c => b ≠ 0 ∧ ((a.val % b.val : ℕ) : ZMod p) = c : ZMod p → ZMod p → ZMod p → Prop) :=
  fun h => Partial.not_unipotent no o (h 5)

theorem unipotent_where_defined :
    ∀ (p : ℕ) [Fact p.Prime], Partial.WhereDefined.Unipotent (fun a b c => b ≠ 0 ∧ ((a.val % b.val : ℕ) : ZMod p) = c : ZMod p → ZMod p → ZMod p → Prop) :=
  fun _ _ a b _ _ ⟨_, e⟩ ⟨_, f⟩ => by
  rw [Nat.mod_self] at e f; exact e.symm.trans f

theorem periodic :
    ¬ ∀ (p : ℕ) [Fact p.Prime], Partial.Periodic (fun a b c => b ≠ 0 ∧ ((a.val % b.val : ℕ) : ZMod p) = c : ZMod p → ZMod p → ZMod p → Prop) :=
  fun h => Partial.periodic_of_no_neutral (Partial.no_neutral no) (h 5)

theorem left_zeropotent :
    ¬ ∀ (p : ℕ) [Fact p.Prime], Partial.LeftZeropotent (fun a b c => b ≠ 0 ∧ ((a.val % b.val : ℕ) : ZMod p) = c : ZMod p → ZMod p → ZMod p → Prop) :=
  fun h => absurd (h 5 1 0 0) (by decide)

theorem right_zeropotent :
    ¬ ∀ (p : ℕ) [Fact p.Prime], Partial.RightZeropotent (fun a b c => b ≠ 0 ∧ ((a.val % b.val : ℕ) : ZMod p) = c : ZMod p → ZMod p → ZMod p → Prop) :=
  fun h => Partial.not_rightZeropotent no o (h 5)

theorem right_zeropotent_where_defined :
    ∀ (p : ℕ) [Fact p.Prime], Partial.WhereDefined.RightZeropotent (fun a b c => b ≠ 0 ∧ ((a.val % b.val : ℕ) : ZMod p) = c : ZMod p → ZMod p → ZMod p → Prop) :=
  fun _ _ a b x v ⟨_, e⟩ ⟨_, f⟩ => by
  rw [Nat.mod_self, Nat.cast_zero] at e; subst e
  rw [ZMod.val_zero, Nat.zero_mod, Nat.cast_zero] at f; exact f.symm

theorem well_defined :
    Partial.WellDefined (fun a b c => b ≠ 0 ∧ ((a.val % b.val : ℕ) : ZMod p) = c : ZMod p → ZMod p → ZMod p → Prop) :=
  by
  rintro a b c d x y rfl rfl ⟨_, h⟩ ⟨_, g⟩; exact h.symm.trans g

theorem left_unar :
    ¬ ∀ (p : ℕ) [Fact p.Prime], Partial.LeftUnar (fun a b c => b ≠ 0 ∧ ((a.val % b.val : ℕ) : ZMod p) = c : ZMod p → ZMod p → ZMod p → Prop) :=
  fun h => Partial.not_leftUnar no o (h 5)

theorem right_unar :
    ¬ ∀ (p : ℕ) [Fact p.Prime], Partial.RightUnar (fun a b c => b ≠ 0 ∧ ((a.val % b.val : ℕ) : ZMod p) = c : ZMod p → ZMod p → ZMod p → Prop) :=
  fun h => absurd (h 5 2 0 1 0) (by decide)

theorem left_zero :
    ¬ ∀ (p : ℕ) [Fact p.Prime], Partial.LeftZero (fun a b c => b ≠ 0 ∧ ((a.val % b.val : ℕ) : ZMod p) = c : ZMod p → ZMod p → ZMod p → Prop) :=
  fun h => Partial.not_leftZero no (h 5)

theorem right_zero :
    ¬ ∀ (p : ℕ) [Fact p.Prime], Partial.RightZero (fun a b c => b ≠ 0 ∧ ((a.val % b.val : ℕ) : ZMod p) = c : ZMod p → ZMod p → ZMod p → Prop) :=
  fun h => Partial.not_rightZero no (h 5)

theorem left_autodistributive :
    ¬ ∀ (p : ℕ) [Fact p.Prime], Partial.LeftAutodistributive (fun a b c => b ≠ 0 ∧ ((a.val % b.val : ℕ) : ZMod p) = c : ZMod p → ZMod p → ZMod p → Prop) :=
  fun h => absurd (h 5 0 1 2 0) (by decide)

theorem right_autodistributive :
    ¬ ∀ (p : ℕ) [Fact p.Prime], Partial.RightAutodistributive (fun a b c => b ≠ 0 ∧ ((a.val % b.val : ℕ) : ZMod p) = c : ZMod p → ZMod p → ZMod p → Prop) :=
  fun h => absurd (h 5 1 0 1 0) (by decide)

theorem power_associative :
    ¬ ∀ (p : ℕ) [Fact p.Prime], Partial.PowerAssociative (fun a b c => b ≠ 0 ∧ ((a.val % b.val : ℕ) : ZMod p) = c : ZMod p → ZMod p → ZMod p → Prop) :=
  fun h => absurd (h 5 1 0 1 0) (by simp only [Partial.Power]; decide)

theorem moufang :
    ¬ ∀ (p : ℕ) [Fact p.Prime], Partial.Moufang (fun a b c => b ≠ 0 ∧ ((a.val % b.val : ℕ) : ZMod p) = c : ZMod p → ZMod p → ZMod p → Prop) :=
  fun h => absurd (h 5 1 1 1 0) (by decide)

theorem left_alternative :
    ¬ ∀ (p : ℕ) [Fact p.Prime], Partial.LeftAlternative (fun a b c => b ≠ 0 ∧ ((a.val % b.val : ℕ) : ZMod p) = c : ZMod p → ZMod p → ZMod p → Prop) :=
  fun h => absurd (h 5 1 1 0) (by decide)

theorem right_alternative :
    ¬ ∀ (p : ℕ) [Fact p.Prime], Partial.RightAlternative (fun a b c => b ≠ 0 ∧ ((a.val % b.val : ℕ) : ZMod p) = c : ZMod p → ZMod p → ZMod p → Prop) :=
  fun h => absurd (h 5 1 0 0) (by decide)

theorem left_semimedial :
    ¬ ∀ (p : ℕ) [Fact p.Prime], Partial.LeftSemimedial (fun a b c => b ≠ 0 ∧ ((a.val % b.val : ℕ) : ZMod p) = c : ZMod p → ZMod p → ZMod p → Prop) :=
  fun h => absurd (h 5 1 2 2 0) (by decide)

theorem right_semimedial :
    ¬ ∀ (p : ℕ) [Fact p.Prime], Partial.RightSemimedial (fun a b c => b ≠ 0 ∧ ((a.val % b.val : ℕ) : ZMod p) = c : ZMod p → ZMod p → ZMod p → Prop) :=
  fun h => absurd (h 5 2 0 1 0) (by decide)

theorem medial :
    ¬ ∀ (p : ℕ) [Fact p.Prime], Partial.Medial (fun a b c => b ≠ 0 ∧ ((a.val % b.val : ℕ) : ZMod p) = c : ZMod p → ZMod p → ZMod p → Prop) :=
  fun h => absurd (h 5 0 1 2 2 0) (by decide)

theorem jordan_identity :
    Partial.JordanIdentity (fun a b c => b ≠ 0 ∧ ((a.val % b.val : ℕ) : ZMod p) = c : ZMod p → ZMod p → ZMod p → Prop) :=
  fun a b v => by
  -- a mod a is 0, so neither side is ever defined
  constructor
  · rintro ⟨x, y, _, ⟨_, rfl⟩, ⟨h, _⟩⟩; simp at h
  · rintro ⟨x, y, ⟨_, rfl⟩, ⟨h, _⟩, _⟩; simp at h

theorem central :
    ¬ ∀ (p : ℕ) [Fact p.Prime], Partial.Central (fun a b c => b ≠ 0 ∧ ((a.val % b.val : ℕ) : ZMod p) = c : ZMod p → ZMod p → ZMod p → Prop) :=
  fun h => Partial.not_central no (h 5)

theorem left_divisible :
    ¬ ∀ (p : ℕ) [Fact p.Prime], Partial.LeftDivisible (fun a b c => b ≠ 0 ∧ ((a.val % b.val : ℕ) : ZMod p) = c : ZMod p → ZMod p → ZMod p → Prop) :=
  fun h => Partial.not_leftDivisible no (h 5)

theorem right_divisible :
    ¬ ∀ (p : ℕ) [Fact p.Prime], Partial.RightDivisible (fun a b c => b ≠ 0 ∧ ((a.val % b.val : ℕ) : ZMod p) = c : ZMod p → ZMod p → ZMod p → Prop) :=
  fun h => absurd (h 5) (by decide)

theorem left_involutory :
    ¬ ∀ (p : ℕ) [Fact p.Prime], Partial.LeftInvolutory (fun a b c => b ≠ 0 ∧ ((a.val % b.val : ℕ) : ZMod p) = c : ZMod p → ZMod p → ZMod p → Prop) :=
  fun h => closed fun p _ => by
    have := h p
    exact fun a b => (this a b).imp fun _ k => k.1

theorem torsion_free :
    ¬ ∀ (p : ℕ) [Fact p.Prime], Partial.TorsionFree (fun a b c => b ≠ 0 ∧ ((a.val % b.val : ℕ) : ZMod p) = c : ZMod p → ZMod p → ZMod p → Prop) :=
  fun h => unital fun p _ => by
    have := h p
    exact Classical.not_not.mp fun u => Repeats.not_unital (well_defined p) u this

theorem diassociative :
    ¬ ∀ (p : ℕ) [Fact p.Prime], Partial.Diassociative (fun a b c => b ≠ 0 ∧ ((a.val % b.val : ℕ) : ZMod p) = c : ZMod p → ZMod p → ZMod p → Prop) :=
  fun h => flexible fun p _ => by
    have := h p
    exact Classical.not_not.mp fun u => Repeats.not_flexible u this

theorem functionally_complete :
    ∀ (p : ℕ) [Fact p.Prime], ¬ Partial.FunctionallyComplete (fun a b c => b ≠ 0 ∧ ((a.val % b.val : ℕ) : ZMod p) = c : ZMod p → ZMod p → ZMod p → Prop) :=
  fun p _ => Repeats.not_complete_of (z := 0) (b := 1) (fun _ h => absurd rfl h.1) one_ne_zero

theorem semisymmetric :
    ¬ ∀ (p : ℕ) [Fact p.Prime], Partial.Semisymmetric (fun a b c => b ≠ 0 ∧ ((a.val % b.val : ℕ) : ZMod p) = c : ZMod p → ZMod p → ZMod p → Prop) :=
  fun h => closed fun p _ => by
    obtain h := h p
    exact Classical.byContradiction fun n => Partial.not_semisymmetric_of n h

theorem inverse_property :
    ¬ ∀ (p : ℕ) [Fact p.Prime], Partial.InverseProperty (fun a b c => b ≠ 0 ∧ ((a.val % b.val : ℕ) : ZMod p) = c : ZMod p → ZMod p → ZMod p → Prop) :=
  fun h => closed fun p _ => by
    obtain h := h p
    exact Classical.byContradiction fun n => Partial.not_inverseProperty_of n h

theorem nilpotent :
    ¬ ∀ (p : ℕ) [Fact p.Prime], Partial.Nilpotent (fun a b c => b ≠ 0 ∧ ((a.val % b.val : ℕ) : ZMod p) = c : ZMod p → ZMod p → ZMod p → Prop) :=
  fun h => closed fun p _ => by
    obtain h := h p
    exact Classical.byContradiction fun n => Partial.not_nilpotent_of n h

theorem solvable :
    ¬ ∀ (p : ℕ) [Fact p.Prime], Partial.Solvable (fun a b c => b ≠ 0 ∧ ((a.val % b.val : ℕ) : ZMod p) = c : ZMod p → ZMod p → ZMod p → Prop) :=
  fun h => closed fun p _ => by
    obtain h := h p
    exact Classical.byContradiction fun n => Partial.not_solvable_of n h

theorem simple :
    ¬ ∀ (p : ℕ) [Fact p.Prime], Partial.Simple (fun a b c => b ≠ 0 ∧ ((a.val % b.val : ℕ) : ZMod p) = c : ZMod p → ZMod p → ZMod p → Prop) :=
  fun h => closed fun p _ => by
    obtain h := h p
    exact Classical.byContradiction fun n => Partial.not_simple_of n h

theorem left_regular :
    ¬ ∀ (p : ℕ) [Fact p.Prime], Partial.LeftRegular (fun a b c => b ≠ 0 ∧ ((a.val % b.val : ℕ) : ZMod p) = c : ZMod p → ZMod p → ZMod p → Prop) :=
  fun h => by
  exact LeftRegular.not_of (well_defined 5) (a := 1) (b := 2) (v := 1) (by decide) (by decide) (h 5)

theorem radicable :
    ∀ (p : ℕ) [Fact p.Prime], ¬ Partial.Radicable (fun a b c => b ≠ 0 ∧ ((a.val % b.val : ℕ) : ZMod p) = c : ZMod p → ZMod p → ZMod p → Prop) :=
  fun p _ => Radicable.Parts.not_square (a := 1) fun x ⟨_, e⟩ => by norm_num at e

theorem rigid :
    ∀ (p : ℕ) [Fact p.Prime], Partial.Rigid (fun a b c => b ≠ 0 ∧ ((a.val % b.val : ℕ) : ZMod p) = c : ZMod p → ZMod p → ZMod p → Prop) :=
  fun _ _ => Symmetries.residues_mod

end binary.fp.mod
