import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Odbas.LeftRegular
import Odbas.Partial
import Odbas.Radicable
import Odbas.Repeats

/-! (ℤ, ^) -/

namespace binary.int.pow
open Odbas

private theorem neutral (e : Int) : ¬ Partial.Neutral (fun a b c => (0 ≤ b ∨ a = 1 ∨ a = -1) ∧ a ^ b.natAbs = c : Int → Int → Int → Prop) e := fun h => by
  have ⟨_, ⟨_, g⟩⟩ := h 0; norm_num at g

theorem closed :
    ¬ Partial.Closed (fun a b c => (0 ≤ b ∨ a = 1 ∨ a = -1) ∧ a ^ b.natAbs = c : Int → Int → Int → Prop) :=
  fun h => by obtain ⟨_, h, _⟩ := h 2 (-1); norm_num at h

theorem unital :
    ¬ Partial.Unital (fun a b c => (0 ≤ b ∨ a = 1 ∨ a = -1) ∧ a ^ b.natAbs = c : Int → Int → Int → Prop) :=
  Partial.unital_of_no_neutral neutral

theorem left_unital :
    ¬ Partial.LeftUnital (fun a b c => (0 ≤ b ∨ a = 1 ∨ a = -1) ∧ a ^ b.natAbs = c : Int → Int → Int → Prop) :=
  fun ⟨e, h, _⟩ => by have ⟨_, h⟩ := h 0; norm_num at h

theorem right_unital :
    Partial.RightUnital (fun a b c => (0 ≤ b ∨ a = 1 ∨ a = -1) ∧ a ^ b.natAbs = c : Int → Int → Int → Prop) :=
  ⟨1, fun a => ⟨.inl (by decide), pow_one a⟩, fun e h => by
    have ⟨h, g⟩ := h 2
    have e0 : 0 ≤ e := by omega
    have : (2 : ℕ) ^ e.natAbs = 2 ^ 1 := by exact_mod_cast g
    have := Nat.pow_right_injective (le_refl 2) this
    omega⟩

theorem inversible :
    ¬ Partial.Inversible (fun a b c => (0 ≤ b ∨ a = 1 ∨ a = -1) ∧ a ^ b.natAbs = c : Int → Int → Int → Prop) :=
  Partial.inversible_of_no_neutral neutral

theorem left_inversible :
    ¬ Partial.LeftInversible (fun a b c => (0 ≤ b ∨ a = 1 ∨ a = -1) ∧ a ^ b.natAbs = c : Int → Int → Int → Prop) :=
  Partial.leftInversible_of_no_neutral neutral

theorem right_inversible :
    ¬ Partial.RightInversible (fun a b c => (0 ≤ b ∨ a = 1 ∨ a = -1) ∧ a ^ b.natAbs = c : Int → Int → Int → Prop) :=
  Partial.rightInversible_of_no_neutral neutral

theorem weakly_inversible :
    ¬ Partial.WeaklyInversible (fun a b c => (0 ≤ b ∨ a = 1 ∨ a = -1) ∧ a ^ b.natAbs = c : Int → Int → Int → Prop) :=
  fun ⟨e, h, i⟩ => by
  rcases h with h | h
  · have ⟨_, h⟩ := h 0; norm_num at h
  · have ⟨h1, h2⟩ := h 2
    have e0 : 0 ≤ e := by omega
    have : (2 : ℕ) ^ e.natAbs = 2 ^ 1 := by exact_mod_cast h2
    have := Nat.pow_right_injective (le_refl 2) this
    obtain rfl : e = 1 := by omega
    -- 2 ○ b = 1 only for b = 0, but 0 ○ 2 is 0
    obtain ⟨b, ⟨hb, g⟩, ⟨_, g'⟩⟩ := i 2
    have : b.natAbs = 0 := by
      by_contra n
      have : (2 : ℕ) ^ b.natAbs = 1 := by exact_mod_cast g
      exact n ((Nat.pow_eq_one.mp this).resolve_left (by decide))
    obtain rfl : b = 0 := by omega
    norm_num at g'

theorem regular :
    ¬ Partial.Regular (fun a b c => (0 ≤ b ∨ a = 1 ∨ a = -1) ∧ a ^ b.natAbs = c : Int → Int → Int → Prop) :=
  fun h => by obtain ⟨x, y, _, ⟨_, g⟩⟩ := h 0; norm_num at g

theorem uniquely_regular :
    ¬ Partial.UniquelyRegular (fun a b c => (0 ≤ b ∨ a = 1 ∨ a = -1) ∧ a ^ b.natAbs = c : Int → Int → Int → Prop) :=
  fun h => by obtain ⟨x, ⟨⟨y, _, ⟨_, g⟩⟩, _⟩, _⟩ := h 0; norm_num at g

theorem left_cancellative :
    ¬ Partial.LeftCancellative (fun a b c => (0 ≤ b ∨ a = 1 ∨ a = -1) ∧ a ^ b.natAbs = c : Int → Int → Int → Prop) :=
  fun h => absurd (h 1 0 1 1 (by norm_num) (by norm_num)) (by norm_num)

theorem right_cancellative :
    ¬ Partial.RightCancellative (fun a b c => (0 ≤ b ∨ a = 1 ∨ a = -1) ∧ a ^ b.natAbs = c : Int → Int → Int → Prop) :=
  fun h => absurd (h 0 1 2 1 (by norm_num) (by norm_num)) (by norm_num)

theorem associative :
    ¬ Partial.Associative (fun a b c => (0 ≤ b ∨ a = 1 ∨ a = -1) ∧ a ^ b.natAbs = c : Int → Int → Int → Prop) :=
  fun h => absurd (h 0 0 0 1) (by norm_num)

theorem flexible :
    ¬ Partial.Flexible (fun a b c => (0 ≤ b ∨ a = 1 ∨ a = -1) ∧ a ^ b.natAbs = c : Int → Int → Int → Prop) :=
  fun h => absurd (h 0 0 1) (by norm_num)

theorem commutative :
    ¬ Partial.Commutative (fun a b c => (0 ≤ b ∨ a = 1 ∨ a = -1) ∧ a ^ b.natAbs = c : Int → Int → Int → Prop) :=
  fun h => absurd (h 0 1 0) (by norm_num)

theorem centerless :
    ¬ Partial.Centerless (fun a b c => (0 ≤ b ∨ a = 1 ∨ a = -1) ∧ a ^ b.natAbs = c : Int → Int → Int → Prop) :=
  Partial.centerless_of_no_neutral neutral

theorem anticommutative :
    ¬ Partial.Anticommutative (fun a b c => (0 ≤ b ∨ a = 1 ∨ a = -1) ∧ a ^ b.natAbs = c : Int → Int → Int → Prop) :=
  Partial.anticommutative_of_no_neutral neutral

theorem left_anticommutative :
    ¬ Partial.LeftAnticommutative (fun a b c => (0 ≤ b ∨ a = 1 ∨ a = -1) ∧ a ^ b.natAbs = c : Int → Int → Int → Prop) :=
  Partial.leftAnticommutative_of_no_neutral neutral

theorem right_anticommutative :
    ¬ Partial.RightAnticommutative (fun a b c => (0 ≤ b ∨ a = 1 ∨ a = -1) ∧ a ^ b.natAbs = c : Int → Int → Int → Prop) :=
  Partial.rightAnticommutative_of_no_neutral neutral

theorem absorbant :
    ¬ Partial.Absorbant (fun a b c => (0 ≤ b ∨ a = 1 ∨ a = -1) ∧ a ^ b.natAbs = c : Int → Int → Int → Prop) :=
  fun ⟨z, h⟩ => by
  have ⟨⟨_, h0⟩, _⟩ := h 1; have ⟨_, ⟨_, h2⟩⟩ := h 0
  have ⟨⟨_, h1⟩, _⟩ := h 2
  rw [one_pow] at h0; subst h0; norm_num at h1

theorem left_absorbant :
    Partial.LeftAbsorbant (fun a b c => (0 ≤ b ∨ a = 1 ∨ a = -1) ∧ a ^ b.natAbs = c : Int → Int → Int → Prop) :=
  ⟨1, fun a => ⟨.inr (.inl rfl), one_pow _⟩⟩

theorem right_absorbant :
    ¬ Partial.RightAbsorbant (fun a b c => (0 ≤ b ∨ a = 1 ∨ a = -1) ∧ a ^ b.natAbs = c : Int → Int → Int → Prop) :=
  fun ⟨z, h⟩ => by
  have ⟨_, h0⟩ := h 1; have ⟨_, h1⟩ := h 2
  rw [one_pow] at h0; subst h0; norm_num at h1

theorem idempotent :
    ¬ Partial.Idempotent (fun a b c => (0 ≤ b ∨ a = 1 ∨ a = -1) ∧ a ^ b.natAbs = c : Int → Int → Int → Prop) :=
  fun h => absurd (h 0) (by norm_num)

theorem conservative :
    ¬ Partial.Conservative (fun a b c => (0 ≤ b ∨ a = 1 ∨ a = -1) ∧ a ^ b.natAbs = c : Int → Int → Int → Prop) :=
  fun h => absurd (h 2 2) (by norm_num)

theorem unipotent :
    ¬ Partial.Unipotent (fun a b c => (0 ≤ b ∨ a = 1 ∨ a = -1) ∧ a ^ b.natAbs = c : Int → Int → Int → Prop) :=
  fun h => absurd (h 0 2 1) (by norm_num)

theorem periodic :
    ¬ Partial.Periodic (fun a b c => (0 ≤ b ∨ a = 1 ∨ a = -1) ∧ a ^ b.natAbs = c : Int → Int → Int → Prop) :=
  Partial.periodic_of_no_neutral neutral

theorem left_zeropotent :
    ¬ Partial.LeftZeropotent (fun a b c => (0 ≤ b ∨ a = 1 ∨ a = -1) ∧ a ^ b.natAbs = c : Int → Int → Int → Prop) :=
  fun h => absurd (h 0 0 0) (by norm_num)

theorem right_zeropotent :
    ¬ Partial.RightZeropotent (fun a b c => (0 ≤ b ∨ a = 1 ∨ a = -1) ∧ a ^ b.natAbs = c : Int → Int → Int → Prop) :=
  fun h => absurd (h 2 0 1) (by norm_num)

theorem well_defined :
    Partial.WellDefined (fun a b c => (0 ≤ b ∨ a = 1 ∨ a = -1) ∧ a ^ b.natAbs = c : Int → Int → Int → Prop) :=
  by rintro a b c d x y rfl rfl ⟨_, h⟩ ⟨_, g⟩; exact h.symm.trans g

theorem left_unar :
    ¬ Partial.LeftUnar (fun a b c => (0 ≤ b ∨ a = 1 ∨ a = -1) ∧ a ^ b.natAbs = c : Int → Int → Int → Prop) :=
  fun h => absurd (h 0 0 1 1) (by norm_num)

theorem right_unar :
    ¬ Partial.RightUnar (fun a b c => (0 ≤ b ∨ a = 1 ∨ a = -1) ∧ a ^ b.natAbs = c : Int → Int → Int → Prop) :=
  fun h => absurd (h 1 0 1 0) (by norm_num)

theorem left_zero :
    ¬ Partial.LeftZero (fun a b c => (0 ≤ b ∨ a = 1 ∨ a = -1) ∧ a ^ b.natAbs = c : Int → Int → Int → Prop) :=
  fun h => absurd (h 0 0) (by norm_num)

theorem right_zero :
    ¬ Partial.RightZero (fun a b c => (0 ≤ b ∨ a = 1 ∨ a = -1) ∧ a ^ b.natAbs = c : Int → Int → Int → Prop) :=
  fun h => absurd (h 0 0) (by norm_num)

theorem left_autodistributive :
    ¬ Partial.LeftAutodistributive (fun a b c => (0 ≤ b ∨ a = 1 ∨ a = -1) ∧ a ^ b.natAbs = c : Int → Int → Int → Prop) :=
  fun h => absurd (h 0 0 0 0) (by norm_num)

theorem right_autodistributive :
    ¬ Partial.RightAutodistributive (fun a b c => (0 ≤ b ∨ a = 1 ∨ a = -1) ∧ a ^ b.natAbs = c : Int → Int → Int → Prop) :=
  fun h => absurd (h 0 0 (-1) 1) (by norm_num)

theorem power_associative :
    ¬ Partial.PowerAssociative (fun a b c => (0 ≤ b ∨ a = 1 ∨ a = -1) ∧ a ^ b.natAbs = c : Int → Int → Int → Prop) :=
  fun h => absurd (h 0 0 1 1) (by norm_num [Partial.Power])

theorem moufang :
    ¬ Partial.Moufang (fun a b c => (0 ≤ b ∨ a = 1 ∨ a = -1) ∧ a ^ b.natAbs = c : Int → Int → Int → Prop) :=
  fun h => absurd (h 0 0 1 0) (by norm_num)

theorem left_alternative :
    ¬ Partial.LeftAlternative (fun a b c => (0 ≤ b ∨ a = 1 ∨ a = -1) ∧ a ^ b.natAbs = c : Int → Int → Int → Prop) :=
  fun h => absurd (h 0 0 1) (by norm_num)

theorem right_alternative :
    ¬ Partial.RightAlternative (fun a b c => (0 ≤ b ∨ a = 1 ∨ a = -1) ∧ a ^ b.natAbs = c : Int → Int → Int → Prop) :=
  fun h => absurd (h 0 0 1) (by norm_num)

theorem left_semimedial :
    ¬ Partial.LeftSemimedial (fun a b c => (0 ≤ b ∨ a = 1 ∨ a = -1) ∧ a ^ b.natAbs = c : Int → Int → Int → Prop) :=
  fun h => absurd (h 0 1 0 1) (by norm_num)

theorem right_semimedial :
    ¬ Partial.RightSemimedial (fun a b c => (0 ≤ b ∨ a = 1 ∨ a = -1) ∧ a ^ b.natAbs = c : Int → Int → Int → Prop) :=
  fun h => absurd (h 0 0 1 0) (by norm_num)

theorem medial :
    ¬ Partial.Medial (fun a b c => (0 ≤ b ∨ a = 1 ∨ a = -1) ∧ a ^ b.natAbs = c : Int → Int → Int → Prop) :=
  fun h => absurd (h 0 0 1 0 1) (by norm_num)

theorem jordan_identity :
    ¬ Partial.JordanIdentity (fun a b c => (0 ≤ b ∨ a = 1 ∨ a = -1) ∧ a ^ b.natAbs = c : Int → Int → Int → Prop) :=
  fun h => absurd (h 2 1 16) (by norm_num)

theorem central :
    ¬ Partial.Central (fun a b c => (0 ≤ b ∨ a = 1 ∨ a = -1) ∧ a ^ b.natAbs = c : Int → Int → Int → Prop) :=
  fun h => absurd (h 0 0 0) (by norm_num)

theorem left_divisible :
    ¬ Partial.LeftDivisible (fun a b c => (0 ≤ b ∨ a = 1 ∨ a = -1) ∧ a ^ b.natAbs = c : Int → Int → Int → Prop) :=
  fun h => by
  obtain ⟨x, ⟨_, g⟩, _⟩ := h 0 0; norm_num at g

theorem right_divisible :
    ¬ Partial.RightDivisible (fun a b c => (0 ≤ b ∨ a = 1 ∨ a = -1) ∧ a ^ b.natAbs = c : Int → Int → Int → Prop) :=
  fun h => by
  obtain ⟨y, ⟨_, g⟩, _⟩ := h 1 0; norm_num at g

theorem left_involutory :
    ¬ Partial.LeftInvolutory (fun a b c => (0 ≤ b ∨ a = 1 ∨ a = -1) ∧ a ^ b.natAbs = c : Int → Int → Int → Prop) :=
  Repeats.not_closed closed

theorem torsion_free :
    ¬ Partial.TorsionFree (fun a b c => (0 ≤ b ∨ a = 1 ∨ a = -1) ∧ a ^ b.natAbs = c : Int → Int → Int → Prop) :=
  Repeats.not_unital well_defined unital

theorem diassociative :
    ¬ Partial.Diassociative (fun a b c => (0 ≤ b ∨ a = 1 ∨ a = -1) ∧ a ^ b.natAbs = c : Int → Int → Int → Prop) :=
  Repeats.not_flexible flexible

theorem functionally_complete :
    ¬ Partial.FunctionallyComplete (fun a b c => (0 ≤ b ∨ a = 1 ∨ a = -1) ∧ a ^ b.natAbs = c : Int → Int → Int → Prop) :=
  Repeats.not_complete_of (z := 1) (b := 0) (fun _ h => by have := h.2; simp at this; exact this.symm) (by decide)

theorem semisymmetric :
    ¬ Partial.Semisymmetric (fun a b c => (0 ≤ b ∨ a = 1 ∨ a = -1) ∧ a ^ b.natAbs = c : Int → Int → Int → Prop) :=
  Partial.not_semisymmetric_of closed

theorem inverse_property :
    ¬ Partial.InverseProperty (fun a b c => (0 ≤ b ∨ a = 1 ∨ a = -1) ∧ a ^ b.natAbs = c : Int → Int → Int → Prop) :=
  Partial.not_inverseProperty_of closed

theorem nilpotent :
    ¬ Partial.Nilpotent (fun a b c => (0 ≤ b ∨ a = 1 ∨ a = -1) ∧ a ^ b.natAbs = c : Int → Int → Int → Prop) :=
  Partial.not_nilpotent_of closed

theorem solvable :
    ¬ Partial.Solvable (fun a b c => (0 ≤ b ∨ a = 1 ∨ a = -1) ∧ a ^ b.natAbs = c : Int → Int → Int → Prop) :=
  Partial.not_solvable_of closed

theorem simple :
    ¬ Partial.Simple (fun a b c => (0 ≤ b ∨ a = 1 ∨ a = -1) ∧ a ^ b.natAbs = c : Int → Int → Int → Prop) :=
  Partial.not_simple_of closed

theorem left_regular :
    ¬ Partial.LeftRegular (fun a b c => (0 ≤ b ∨ a = 1 ∨ a = -1) ∧ a ^ b.natAbs = c : Int → Int → Int → Prop) :=
  LeftRegular.not_of_unital well_defined right_unital idempotent

theorem radicable :
    ¬ Partial.Radicable (fun a b c => (0 ≤ b ∨ a = 1 ∨ a = -1) ∧ a ^ b.natAbs = c : Int → Int → Int → Prop) :=
  Radicable.Parts.not_square (a := 0) fun x ⟨_, h⟩ => by
    obtain rfl := eq_zero_of_pow_eq_zero h
    norm_num at h

end binary.int.pow
