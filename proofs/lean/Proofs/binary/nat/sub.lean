import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Odbas.LeftRegular
import Odbas.NearMisses
import Odbas.Partial
import Odbas.Radicable
import Odbas.Repeats
import Odbas.Symmetries

/-! (ℕ, −) -/

namespace binary.nat.sub
open Odbas

private theorem neutral (e : Nat) : ¬ Partial.Neutral (fun a b c => b ≤ a ∧ a - b = c) e := fun h => by
  have ⟨⟨_, _⟩, ⟨_, _⟩⟩ := h 1; omega

theorem closed : ¬ Partial.Closed (fun a b c => b ≤ a ∧ a - b = c : Nat → Nat → Nat → Prop) :=
  fun h => by obtain ⟨_, _, _⟩ := h 0 1; omega

theorem unital : ¬ Partial.Unital (fun a b c => b ≤ a ∧ a - b = c : Nat → Nat → Nat → Prop) :=
  Partial.unital_of_no_neutral neutral

theorem left_unital :
    ¬ Partial.LeftUnital (fun a b c => b ≤ a ∧ a - b = c : Nat → Nat → Nat → Prop) :=
  fun ⟨e, h, _⟩ => by have ⟨_, _⟩ := h 1; have ⟨_, _⟩ := h 2; omega

theorem right_unital :
    Partial.RightUnital (fun a b c => b ≤ a ∧ a - b = c : Nat → Nat → Nat → Prop) :=
  ⟨0, fun a => ⟨Nat.zero_le a, Nat.sub_zero a⟩, fun e h => by have ⟨_, _⟩ := h e; omega⟩

theorem inversible :
    ¬ Partial.Inversible (fun a b c => b ≤ a ∧ a - b = c : Nat → Nat → Nat → Prop) :=
  Partial.inversible_of_no_neutral neutral

theorem left_inversible :
    ¬ Partial.LeftInversible (fun a b c => b ≤ a ∧ a - b = c : Nat → Nat → Nat → Prop) :=
  Partial.leftInversible_of_no_neutral neutral

theorem right_inversible :
    ¬ Partial.RightInversible (fun a b c => b ≤ a ∧ a - b = c : Nat → Nat → Nat → Prop) :=
  Partial.rightInversible_of_no_neutral neutral

theorem weakly_inversible :
    Partial.WeaklyInversible (fun a b c => b ≤ a ∧ a - b = c : Nat → Nat → Nat → Prop) :=
  ⟨0, .inr fun a => ⟨Nat.zero_le a, Nat.sub_zero a⟩,
    fun a => ⟨a, ⟨Nat.le_refl a, Nat.sub_self a⟩, ⟨Nat.le_refl a, Nat.sub_self a⟩⟩⟩

theorem regular : ¬ Partial.Regular (fun a b c => b ≤ a ∧ a - b = c : Nat → Nat → Nat → Prop) :=
  fun h => by obtain ⟨_, _, ⟨_, _⟩, ⟨_, _⟩⟩ := h 1; omega

theorem uniquely_regular :
    ¬ Partial.UniquelyRegular (fun a b c => b ≤ a ∧ a - b = c : Nat → Nat → Nat → Prop) :=
  fun h => by obtain ⟨_, ⟨⟨_, ⟨_, _⟩, ⟨_, _⟩⟩, _⟩, _⟩ := h 1; omega

theorem left_cancellative :
    Partial.LeftCancellative (fun a b c => b ≤ a ∧ a - b = c : Nat → Nat → Nat → Prop) :=
  by rintro a b c x ⟨_, _⟩ ⟨_, _⟩; omega

theorem right_cancellative :
    Partial.RightCancellative (fun a b c => b ≤ a ∧ a - b = c : Nat → Nat → Nat → Prop) :=
  by rintro a b c x ⟨_, _⟩ ⟨_, _⟩; omega

theorem associative :
    ¬ Partial.Associative (fun a b c => b ≤ a ∧ a - b = c : Nat → Nat → Nat → Prop) :=
  fun h => absurd (h 0 1 1 0) (by norm_num)

theorem flexible : ¬ Partial.Flexible (fun a b c => b ≤ a ∧ a - b = c : Nat → Nat → Nat → Prop) :=
  fun h => absurd (h 1 0 0) (by norm_num)

theorem commutative :
    ¬ Partial.Commutative (fun a b c => b ≤ a ∧ a - b = c : Nat → Nat → Nat → Prop) :=
  fun h => absurd (h 0 1 1) (by norm_num)

theorem centerless : ¬ Partial.Centerless (fun a b c => b ≤ a ∧ a - b = c : Nat → Nat → Nat → Prop) :=
  Partial.centerless_of_no_neutral neutral

theorem anticommutative :
    ¬ Partial.Anticommutative (fun a b c => b ≤ a ∧ a - b = c : Nat → Nat → Nat → Prop) :=
  Partial.anticommutative_of_no_neutral neutral

theorem left_anticommutative :
    ¬ Partial.LeftAnticommutative (fun a b c => b ≤ a ∧ a - b = c : Nat → Nat → Nat → Prop) :=
  Partial.leftAnticommutative_of_no_neutral neutral

theorem right_anticommutative :
    ¬ Partial.RightAnticommutative (fun a b c => b ≤ a ∧ a - b = c : Nat → Nat → Nat → Prop) :=
  Partial.rightAnticommutative_of_no_neutral neutral

theorem absorbant :
    ¬ Partial.Absorbant (fun a b c => b ≤ a ∧ a - b = c : Nat → Nat → Nat → Prop) :=
  fun ⟨z, h⟩ => by have ⟨⟨_, _⟩, _⟩ := h 0; have ⟨⟨_, _⟩, _⟩ := h 1; omega

theorem left_absorbant :
    ¬ Partial.LeftAbsorbant (fun a b c => b ≤ a ∧ a - b = c : Nat → Nat → Nat → Prop) :=
  fun ⟨z, h⟩ => by have ⟨_, _⟩ := h 1; omega

theorem right_absorbant :
    ¬ Partial.RightAbsorbant (fun a b c => b ≤ a ∧ a - b = c : Nat → Nat → Nat → Prop) :=
  fun ⟨z, h⟩ => by have ⟨_, _⟩ := h 0; have ⟨_, _⟩ := h 1; omega

theorem idempotent :
    ¬ Partial.Idempotent (fun a b c => b ≤ a ∧ a - b = c : Nat → Nat → Nat → Prop) :=
  fun h => by have ⟨_, _⟩ := h 1; omega

theorem conservative :
    ¬ Partial.Conservative (fun a b c => b ≤ a ∧ a - b = c : Nat → Nat → Nat → Prop) :=
  fun h => by rcases h 0 1 with ⟨_, _⟩ | ⟨_, _⟩ <;> omega

theorem unipotent : Partial.Unipotent (fun a b c => b ≤ a ∧ a - b = c : Nat → Nat → Nat → Prop) :=
  fun a b v => by constructor <;> rintro ⟨_, _⟩ <;> constructor <;> omega

theorem periodic : ¬ Partial.Periodic (fun a b c => b ≤ a ∧ a - b = c : Nat → Nat → Nat → Prop) :=
  Partial.periodic_of_no_neutral neutral

theorem left_zeropotent :
    ¬ Partial.LeftZeropotent (fun a b c => b ≤ a ∧ a - b = c : Nat → Nat → Nat → Prop) :=
  fun h => absurd (h 0 1 1) (by norm_num)

theorem right_zeropotent :
    ¬ Partial.RightZeropotent (fun a b c => b ≤ a ∧ a - b = c : Nat → Nat → Nat → Prop) :=
  fun h => absurd (h 0 1 0) (by norm_num)

theorem right_zeropotent_where_defined :
    Partial.WhereDefined.RightZeropotent (fun a b c => b ≤ a ∧ a - b = c : Nat → Nat → Nat → Prop) :=
  fun a b x v ⟨_, e⟩ ⟨_, f⟩ => by omega

theorem well_defined :
    Partial.WellDefined (fun a b c => b ≤ a ∧ a - b = c : Nat → Nat → Nat → Prop) :=
  by rintro a b c d x y rfl rfl ⟨_, _⟩ ⟨_, _⟩; omega

theorem left_unar :
    ¬ Partial.LeftUnar (fun a b c => b ≤ a ∧ a - b = c : Nat → Nat → Nat → Prop) :=
  fun h => absurd (h 0 0 1 0) (by norm_num)

theorem right_unar :
    ¬ Partial.RightUnar (fun a b c => b ≤ a ∧ a - b = c : Nat → Nat → Nat → Prop) :=
  fun h => absurd (h 0 0 1 0) (by norm_num)

theorem left_zero :
    ¬ Partial.LeftZero (fun a b c => b ≤ a ∧ a - b = c : Nat → Nat → Nat → Prop) :=
  fun h => by have ⟨_, _⟩ := h 1 1; omega

theorem right_zero :
    ¬ Partial.RightZero (fun a b c => b ≤ a ∧ a - b = c : Nat → Nat → Nat → Prop) :=
  fun h => by have ⟨_, _⟩ := h 1 1; omega

theorem left_autodistributive :
    ¬ Partial.LeftAutodistributive (fun a b c => b ≤ a ∧ a - b = c : Nat → Nat → Nat → Prop) :=
  fun h => absurd (h 0 1 1 0) (by norm_num)

theorem right_autodistributive :
    ¬ Partial.RightAutodistributive (fun a b c => b ≤ a ∧ a - b = c : Nat → Nat → Nat → Prop) :=
  fun h => absurd (h 1 1 0 0) (by norm_num)

theorem power_associative :
    ¬ Partial.PowerAssociative (fun a b c => b ≤ a ∧ a - b = c : Nat → Nat → Nat → Prop) :=
  fun h => absurd (h 1 0 1 1) (by norm_num [Partial.Power])

theorem moufang : ¬ Partial.Moufang (fun a b c => b ≤ a ∧ a - b = c : Nat → Nat → Nat → Prop) :=
  fun h => absurd (h 1 0 0 0) (by norm_num)

theorem left_alternative :
    ¬ Partial.LeftAlternative (fun a b c => b ≤ a ∧ a - b = c : Nat → Nat → Nat → Prop) :=
  fun h => absurd (h 1 1 1) (by norm_num)

theorem right_alternative :
    ¬ Partial.RightAlternative (fun a b c => b ≤ a ∧ a - b = c : Nat → Nat → Nat → Prop) :=
  fun h => absurd (h 1 0 0) (by norm_num)

theorem left_semimedial :
    ¬ Partial.LeftSemimedial (fun a b c => b ≤ a ∧ a - b = c : Nat → Nat → Nat → Prop) :=
  fun h => absurd (h 0 1 1 0) (by norm_num)

theorem right_semimedial :
    ¬ Partial.RightSemimedial (fun a b c => b ≤ a ∧ a - b = c : Nat → Nat → Nat → Prop) :=
  fun h => absurd (h 1 0 0 0) (by norm_num)

theorem medial : ¬ Partial.Medial (fun a b c => b ≤ a ∧ a - b = c : Nat → Nat → Nat → Prop) :=
  fun h => absurd (h 0 0 1 1 0) (by norm_num)

theorem jordan_identity :
    Partial.JordanIdentity (fun a b c => b ≤ a ∧ a - b = c : Nat → Nat → Nat → Prop) :=
  fun a b v => by
  constructor
  · rintro ⟨_, _, ⟨_, rfl⟩, ⟨_, rfl⟩, ⟨_, _⟩⟩
    exact ⟨_, _, ⟨by omega, rfl⟩, ⟨by omega, rfl⟩, by omega, by omega⟩
  · rintro ⟨_, _, ⟨_, rfl⟩, ⟨_, rfl⟩, ⟨_, _⟩⟩
    exact ⟨_, _, ⟨by omega, rfl⟩, ⟨by omega, rfl⟩, by omega, by omega⟩

theorem central : ¬ Partial.Central (fun a b c => b ≤ a ∧ a - b = c : Nat → Nat → Nat → Prop) :=
  fun h => by obtain ⟨_, _, _, ⟨_, _⟩, _⟩ := h 0 0 1; omega

theorem left_divisible :
    Partial.LeftDivisible (fun a b c => b ≤ a ∧ a - b = c : Nat → Nat → Nat → Prop) :=
  fun a b => ⟨b + a, ⟨by omega, by omega⟩, by rintro y ⟨_, _⟩; omega⟩

theorem right_divisible :
    ¬ Partial.RightDivisible (fun a b c => b ≤ a ∧ a - b = c : Nat → Nat → Nat → Prop) :=
  fun h => by obtain ⟨_, ⟨_, _⟩, _⟩ := h 0 1; omega

theorem left_involutory :
    ¬ Partial.LeftInvolutory (fun a b c => b ≤ a ∧ a - b = c : Nat → Nat → Nat → Prop) :=
  Repeats.not_closed closed

theorem left_involutory_where_defined :
    Partial.WhereDefined.LeftInvolutory (fun a b c => b ≤ a ∧ a - b = c : Nat → Nat → Nat → Prop) :=
  fun a b x v ⟨h, e⟩ ⟨k, i⟩ => by omega

theorem torsion_free :
    ¬ Partial.TorsionFree (fun a b c => b ≤ a ∧ a - b = c : Nat → Nat → Nat → Prop) :=
  Repeats.not_unital well_defined unital

theorem diassociative :
    ¬ Partial.Diassociative (fun a b c => b ≤ a ∧ a - b = c : Nat → Nat → Nat → Prop) :=
  Repeats.not_flexible flexible

theorem functionally_complete :
    ¬ Partial.FunctionallyComplete (fun a b c => b ≤ a ∧ a - b = c : Nat → Nat → Nat → Prop) :=
  Repeats.not_complete_of (z := 0) (b := 1) (fun _ h => by omega) (by decide)

theorem semisymmetric :
    ¬ Partial.Semisymmetric (fun a b c => b ≤ a ∧ a - b = c : Nat → Nat → Nat → Prop) :=
  Partial.not_semisymmetric_of closed

theorem inverse_property :
    ¬ Partial.InverseProperty (fun a b c => b ≤ a ∧ a - b = c : Nat → Nat → Nat → Prop) :=
  Partial.not_inverseProperty_of closed

theorem nilpotent : ¬ Partial.Nilpotent (fun a b c => b ≤ a ∧ a - b = c : Nat → Nat → Nat → Prop) :=
  Partial.not_nilpotent_of closed

theorem solvable : ¬ Partial.Solvable (fun a b c => b ≤ a ∧ a - b = c : Nat → Nat → Nat → Prop) :=
  Partial.not_solvable_of closed

theorem simple : ¬ Partial.Simple (fun a b c => b ≤ a ∧ a - b = c : Nat → Nat → Nat → Prop) :=
  Partial.not_simple_of closed

theorem left_regular :
    ¬ Partial.LeftRegular (fun a b c => b ≤ a ∧ a - b = c : Nat → Nat → Nat → Prop) :=
  LeftRegular.not_of_unital well_defined right_unital idempotent

theorem radicable : ¬ Partial.Radicable (fun a b c => b ≤ a ∧ a - b = c : Nat → Nat → Nat → Prop) :=
  Radicable.Parts.not_square (a := 1) fun x ⟨_, e⟩ => by omega

theorem rigid : Partial.Rigid (fun a b c => b ≤ a ∧ a - b = c : Nat → Nat → Nat → Prop) :=
  fun f g _ k h a => Symmetries.counted k (fun a b => by
    have := ((h (a + b) b a).mp ⟨Nat.le_add_left b a, Nat.add_sub_cancel a b⟩); omega) a

end binary.nat.sub
