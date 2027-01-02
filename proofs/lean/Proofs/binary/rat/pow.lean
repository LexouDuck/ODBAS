import Mathlib.Tactic.NormNum
import Odbas.LeftRegular
import Odbas.Powers
import Odbas.Radicable
import Odbas.Repeats
import Proofs.binary.nat.pow

/-! (ℚ, ^) -/

namespace binary.rat.pow
open Odbas

/-- The operation, to be written shorter. -/
private abbrev op : ℚ → ℚ → ℚ → Prop := (fun a b c => Odbas.Powers.Defined a b ∧ (a : ℝ) ^ (b : ℝ) = c : ℚ → ℚ → ℚ → Prop)
private theorem part : Part.Among op Nat.pow Nat.cast where
  injective h := Nat.cast_injective h
  same m n c := by
    have e : ((m : ℕ) : ℝ) ^ ((n : ℕ) : ℝ) = ((m ^ n : ℕ) : ℝ) := by rw [Real.rpow_natCast]; push_cast; rfl
    constructor
    · rintro ⟨_, h⟩
      have h : ((m : ℚ) : ℝ) ^ ((n : ℚ) : ℝ) = c := h
      rw [Rat.cast_natCast, Rat.cast_natCast, e] at h; exact_mod_cast h.symm
    · rintro rfl
      exact ⟨by simpa using Powers.defined_nat m n, by simpa using e⟩
private theorem one_left (a c : ℚ) (h : op 1 a c) : c = 1 := by
  have h := h.2; rw [Rat.cast_one, Real.one_rpow] at h; exact_mod_cast h.symm
private theorem to_one (a : ℚ) : op a 1 a := ⟨by
    rcases eq_or_ne a 0 with rfl | h
    · exact .inr (.inl ⟨by simp, by simp⟩)
    · exact .inr (.inr ⟨by exact_mod_cast h, 1, by simp⟩), by simp⟩
private theorem zero (a c : ℚ) (h : op a 0 c) : c = 1 := by
  have h := h.2; rw [Rat.cast_zero, Real.rpow_zero] at h; exact_mod_cast h.symm
private theorem no_left (e : ℚ) : ¬ ∀ a, op e a a := fun h => zero_ne_one (zero e 0 (h 0))
private theorem no (e : ℚ) : ¬ Partial.Neutral op e := fun n => no_left e fun a => (n a).2
/-- 2 is the only b such that 2 ^ b is 4, and so on. -/
private theorem only (n : ℕ) (b : ℚ) (h : op 2 b (2 ^ n)) : b = n := by
  have h := h.2
  have h : (2 : ℝ) ^ (b : ℝ) = 2 ^ (n : ℝ) := by rw [Real.rpow_natCast]; exact_mod_cast h
  have := (Real.strictMono_rpow_of_base_gt_one one_lt_two).injective h
  exact_mod_cast this

theorem left_cancellative :
    ¬ Partial.LeftCancellative (fun a b c => Odbas.Powers.Defined a b ∧ (a : ℝ) ^ (b : ℝ) = c : ℚ → ℚ → ℚ → Prop) :=
  Part.leftCancellative_among part binary.nat.pow.left_cancellative

theorem right_cancellative :
    ¬ Partial.RightCancellative (fun a b c => Odbas.Powers.Defined a b ∧ (a : ℝ) ^ (b : ℝ) = c : ℚ → ℚ → ℚ → Prop) :=
  Part.rightCancellative_among part binary.nat.pow.right_cancellative

theorem associative :
    ¬ Partial.Associative (fun a b c => Odbas.Powers.Defined a b ∧ (a : ℝ) ^ (b : ℝ) = c : ℚ → ℚ → ℚ → Prop) :=
  Part.associative_among part binary.nat.pow.associative

theorem flexible :
    ¬ Partial.Flexible (fun a b c => Odbas.Powers.Defined a b ∧ (a : ℝ) ^ (b : ℝ) = c : ℚ → ℚ → ℚ → Prop) :=
  Part.flexible_among part binary.nat.pow.flexible

theorem commutative :
    ¬ Partial.Commutative (fun a b c => Odbas.Powers.Defined a b ∧ (a : ℝ) ^ (b : ℝ) = c : ℚ → ℚ → ℚ → Prop) :=
  Part.commutative_among part binary.nat.pow.commutative

theorem idempotent :
    ¬ Partial.Idempotent (fun a b c => Odbas.Powers.Defined a b ∧ (a : ℝ) ^ (b : ℝ) = c : ℚ → ℚ → ℚ → Prop) :=
  Part.idempotent_among part binary.nat.pow.idempotent

theorem conservative :
    ¬ Partial.Conservative (fun a b c => Odbas.Powers.Defined a b ∧ (a : ℝ) ^ (b : ℝ) = c : ℚ → ℚ → ℚ → Prop) :=
  Part.conservative_among part binary.nat.pow.conservative

theorem unipotent :
    ¬ Partial.Unipotent (fun a b c => Odbas.Powers.Defined a b ∧ (a : ℝ) ^ (b : ℝ) = c : ℚ → ℚ → ℚ → Prop) :=
  Part.unipotent_among part binary.nat.pow.unipotent

theorem left_zeropotent :
    ¬ Partial.LeftZeropotent (fun a b c => Odbas.Powers.Defined a b ∧ (a : ℝ) ^ (b : ℝ) = c : ℚ → ℚ → ℚ → Prop) :=
  Part.leftZeropotent_among part binary.nat.pow.left_zeropotent

theorem right_zeropotent :
    ¬ Partial.RightZeropotent (fun a b c => Odbas.Powers.Defined a b ∧ (a : ℝ) ^ (b : ℝ) = c : ℚ → ℚ → ℚ → Prop) :=
  Part.rightZeropotent_among part binary.nat.pow.right_zeropotent

theorem left_unar :
    ¬ Partial.LeftUnar (fun a b c => Odbas.Powers.Defined a b ∧ (a : ℝ) ^ (b : ℝ) = c : ℚ → ℚ → ℚ → Prop) :=
  Part.leftUnar_among part binary.nat.pow.left_unar

theorem right_unar :
    ¬ Partial.RightUnar (fun a b c => Odbas.Powers.Defined a b ∧ (a : ℝ) ^ (b : ℝ) = c : ℚ → ℚ → ℚ → Prop) :=
  Part.rightUnar_among part binary.nat.pow.right_unar

theorem left_zero :
    ¬ Partial.LeftZero (fun a b c => Odbas.Powers.Defined a b ∧ (a : ℝ) ^ (b : ℝ) = c : ℚ → ℚ → ℚ → Prop) :=
  Part.leftZero_among part binary.nat.pow.left_zero

theorem right_zero :
    ¬ Partial.RightZero (fun a b c => Odbas.Powers.Defined a b ∧ (a : ℝ) ^ (b : ℝ) = c : ℚ → ℚ → ℚ → Prop) :=
  Part.rightZero_among part binary.nat.pow.right_zero

theorem left_autodistributive :
    ¬ Partial.LeftAutodistributive (fun a b c => Odbas.Powers.Defined a b ∧ (a : ℝ) ^ (b : ℝ) = c : ℚ → ℚ → ℚ → Prop) :=
  Part.leftAutodistributive_among part binary.nat.pow.left_autodistributive

theorem right_autodistributive :
    ¬ Partial.RightAutodistributive (fun a b c => Odbas.Powers.Defined a b ∧ (a : ℝ) ^ (b : ℝ) = c : ℚ → ℚ → ℚ → Prop) :=
  Part.rightAutodistributive_among part binary.nat.pow.right_autodistributive

theorem power_associative :
    ¬ Partial.PowerAssociative (fun a b c => Odbas.Powers.Defined a b ∧ (a : ℝ) ^ (b : ℝ) = c : ℚ → ℚ → ℚ → Prop) :=
  Part.powerAssociative_among part binary.nat.pow.power_associative

theorem moufang :
    ¬ Partial.Moufang (fun a b c => Odbas.Powers.Defined a b ∧ (a : ℝ) ^ (b : ℝ) = c : ℚ → ℚ → ℚ → Prop) :=
  Part.moufang_among part binary.nat.pow.moufang

theorem left_alternative :
    ¬ Partial.LeftAlternative (fun a b c => Odbas.Powers.Defined a b ∧ (a : ℝ) ^ (b : ℝ) = c : ℚ → ℚ → ℚ → Prop) :=
  Part.leftAlternative_among part binary.nat.pow.left_alternative

theorem right_alternative :
    ¬ Partial.RightAlternative (fun a b c => Odbas.Powers.Defined a b ∧ (a : ℝ) ^ (b : ℝ) = c : ℚ → ℚ → ℚ → Prop) :=
  Part.rightAlternative_among part binary.nat.pow.right_alternative

theorem left_semimedial :
    ¬ Partial.LeftSemimedial (fun a b c => Odbas.Powers.Defined a b ∧ (a : ℝ) ^ (b : ℝ) = c : ℚ → ℚ → ℚ → Prop) :=
  Part.leftSemimedial_among part binary.nat.pow.left_semimedial

theorem right_semimedial :
    ¬ Partial.RightSemimedial (fun a b c => Odbas.Powers.Defined a b ∧ (a : ℝ) ^ (b : ℝ) = c : ℚ → ℚ → ℚ → Prop) :=
  Part.rightSemimedial_among part binary.nat.pow.right_semimedial

theorem medial :
    ¬ Partial.Medial (fun a b c => Odbas.Powers.Defined a b ∧ (a : ℝ) ^ (b : ℝ) = c : ℚ → ℚ → ℚ → Prop) :=
  Part.medial_among part binary.nat.pow.medial

theorem jordan_identity :
    ¬ Partial.JordanIdentity (fun a b c => Odbas.Powers.Defined a b ∧ (a : ℝ) ^ (b : ℝ) = c : ℚ → ℚ → ℚ → Prop) :=
  Part.jordanIdentity_among part binary.nat.pow.jordan_identity

theorem central :
    ¬ Partial.Central (fun a b c => Odbas.Powers.Defined a b ∧ (a : ℝ) ^ (b : ℝ) = c : ℚ → ℚ → ℚ → Prop) :=
  Part.central_among part binary.nat.pow.central

theorem unital :
    ¬ Partial.Unital (fun a b c => Odbas.Powers.Defined a b ∧ (a : ℝ) ^ (b : ℝ) = c : ℚ → ℚ → ℚ → Prop) :=
  Partial.unital_of_no_neutral no

theorem centerless :
    ¬ Partial.Centerless (fun a b c => Odbas.Powers.Defined a b ∧ (a : ℝ) ^ (b : ℝ) = c : ℚ → ℚ → ℚ → Prop) :=
  Partial.centerless_of_no_neutral no

theorem inversible :
    ¬ Partial.Inversible (fun a b c => Odbas.Powers.Defined a b ∧ (a : ℝ) ^ (b : ℝ) = c : ℚ → ℚ → ℚ → Prop) :=
  Partial.inversible_of_no_neutral no

theorem left_inversible :
    ¬ Partial.LeftInversible (fun a b c => Odbas.Powers.Defined a b ∧ (a : ℝ) ^ (b : ℝ) = c : ℚ → ℚ → ℚ → Prop) :=
  Partial.leftInversible_of_no_neutral no

theorem right_inversible :
    ¬ Partial.RightInversible (fun a b c => Odbas.Powers.Defined a b ∧ (a : ℝ) ^ (b : ℝ) = c : ℚ → ℚ → ℚ → Prop) :=
  Partial.rightInversible_of_no_neutral no

theorem anticommutative :
    ¬ Partial.Anticommutative (fun a b c => Odbas.Powers.Defined a b ∧ (a : ℝ) ^ (b : ℝ) = c : ℚ → ℚ → ℚ → Prop) :=
  Partial.anticommutative_of_no_neutral no

theorem left_anticommutative :
    ¬ Partial.LeftAnticommutative (fun a b c => Odbas.Powers.Defined a b ∧ (a : ℝ) ^ (b : ℝ) = c : ℚ → ℚ → ℚ → Prop) :=
  Partial.leftAnticommutative_of_no_neutral no

theorem right_anticommutative :
    ¬ Partial.RightAnticommutative (fun a b c => Odbas.Powers.Defined a b ∧ (a : ℝ) ^ (b : ℝ) = c : ℚ → ℚ → ℚ → Prop) :=
  Partial.rightAnticommutative_of_no_neutral no

theorem periodic :
    ¬ Partial.Periodic (fun a b c => Odbas.Powers.Defined a b ∧ (a : ℝ) ^ (b : ℝ) = c : ℚ → ℚ → ℚ → Prop) :=
  Partial.periodic_of_no_neutral no

theorem left_unital :
    ¬ Partial.LeftUnital (fun a b c => Odbas.Powers.Defined a b ∧ (a : ℝ) ^ (b : ℝ) = c : ℚ → ℚ → ℚ → Prop) :=
  fun ⟨e, h, _⟩ => no_left e h

theorem closed :
    ¬ Partial.Closed (fun a b c => Odbas.Powers.Defined a b ∧ (a : ℝ) ^ (b : ℝ) = c : ℚ → ℚ → ℚ → Prop) :=
  fun h => by
  obtain ⟨c, h, _⟩ := h 0 (-1)
  rcases h with h | ⟨_, h⟩ | ⟨h, _⟩
  · exact lt_irrefl (0 : ℝ) (by simpa using h)
  · norm_num at h
  · exact h (by simp)

theorem well_defined :
    Partial.WellDefined (fun a b c => Odbas.Powers.Defined a b ∧ (a : ℝ) ^ (b : ℝ) = c : ℚ → ℚ → ℚ → Prop) :=
  by
  rintro a b c d x y rfl rfl ⟨_, h⟩ ⟨_, k⟩
  exact_mod_cast h.symm.trans k

theorem right_unital :
    Partial.RightUnital (fun a b c => Odbas.Powers.Defined a b ∧ (a : ℝ) ^ (b : ℝ) = c : ℚ → ℚ → ℚ → Prop) :=
  ⟨1, to_one, fun e h => by
  have := only 1 e (by rw [pow_one]; exact h 2); simpa using this⟩

theorem weakly_inversible :
    ¬ Partial.WeaklyInversible (fun a b c => Odbas.Powers.Defined a b ∧ (a : ℝ) ^ (b : ℝ) = c : ℚ → ℚ → ℚ → Prop) :=
  fun ⟨e, h, i⟩ => by
  rcases h with h | h
  · exact no_left e h
  · obtain rfl : e = 1 := by have := only 1 e (by rw [pow_one]; exact h 2); simpa using this
    obtain ⟨b, h1, h2⟩ := i 2
    obtain rfl : b = 0 := by have := only 0 b (by rw [pow_zero]; exact h1); simpa using this
    have h2 := h2.2; norm_num at h2

theorem regular :
    ¬ Partial.Regular (fun a b c => Odbas.Powers.Defined a b ∧ (a : ℝ) ^ (b : ℝ) = c : ℚ → ℚ → ℚ → Prop) :=
  fun h => by
  obtain ⟨x, y, _, h⟩ := h 0; exact zero_ne_one (zero y 0 h)

theorem uniquely_regular :
    ¬ Partial.UniquelyRegular (fun a b c => Odbas.Powers.Defined a b ∧ (a : ℝ) ^ (b : ℝ) = c : ℚ → ℚ → ℚ → Prop) :=
  fun h => by
  obtain ⟨x, ⟨⟨y, _, h⟩, _⟩, _⟩ := h 0; exact zero_ne_one (zero y 0 h)

theorem left_absorbant :
    Partial.LeftAbsorbant (fun a b c => Odbas.Powers.Defined a b ∧ (a : ℝ) ^ (b : ℝ) = c : ℚ → ℚ → ℚ → Prop) :=
  ⟨1, fun a => ⟨.inl (by simp), by simp⟩⟩

theorem absorbant :
    ¬ Partial.Absorbant (fun a b c => Odbas.Powers.Defined a b ∧ (a : ℝ) ^ (b : ℝ) = c : ℚ → ℚ → ℚ → Prop) :=
  fun ⟨z, h⟩ => by
  obtain rfl := one_left z z (h 1).1
  have h := (h 2).1.2; norm_num at h

theorem right_absorbant :
    ¬ Partial.RightAbsorbant (fun a b c => Odbas.Powers.Defined a b ∧ (a : ℝ) ^ (b : ℝ) = c : ℚ → ℚ → ℚ → Prop) :=
  fun ⟨z, h⟩ => by
  obtain rfl := one_left z z (h 1)
  have h := (h 2).2; norm_num at h

theorem left_divisible :
    ¬ Partial.LeftDivisible (fun a b c => Odbas.Powers.Defined a b ∧ (a : ℝ) ^ (b : ℝ) = c : ℚ → ℚ → ℚ → Prop) :=
  fun h => by
  obtain ⟨x, h, _⟩ := h 0 0; exact zero_ne_one (zero x 0 h)

theorem right_divisible :
    ¬ Partial.RightDivisible (fun a b c => Odbas.Powers.Defined a b ∧ (a : ℝ) ^ (b : ℝ) = c : ℚ → ℚ → ℚ → Prop) :=
  fun h => by
  obtain ⟨x, h, _⟩ := h 1 0; exact zero_ne_one (one_left x 0 h)

theorem left_involutory :
    ¬ Partial.LeftInvolutory (fun a b c => Odbas.Powers.Defined a b ∧ (a : ℝ) ^ (b : ℝ) = c : ℚ → ℚ → ℚ → Prop) :=
  Repeats.not_closed closed

theorem torsion_free :
    ¬ Partial.TorsionFree (fun a b c => Odbas.Powers.Defined a b ∧ (a : ℝ) ^ (b : ℝ) = c : ℚ → ℚ → ℚ → Prop) :=
  Repeats.not_unital well_defined unital

theorem diassociative :
    ¬ Partial.Diassociative (fun a b c => Odbas.Powers.Defined a b ∧ (a : ℝ) ^ (b : ℝ) = c : ℚ → ℚ → ℚ → Prop) :=
  Repeats.not_flexible flexible

theorem functionally_complete :
    ¬ Partial.FunctionallyComplete (fun a b c => Odbas.Powers.Defined a b ∧ (a : ℝ) ^ (b : ℝ) = c : ℚ → ℚ → ℚ → Prop) :=
  Repeats.not_complete_of (z := 1) (b := 0) (fun v h => by have := h.2; simp at this; exact_mod_cast this.symm) zero_ne_one

theorem semisymmetric :
    ¬ Partial.Semisymmetric (fun a b c => Odbas.Powers.Defined a b ∧ (a : ℝ) ^ (b : ℝ) = c : ℚ → ℚ → ℚ → Prop) :=
  Partial.not_semisymmetric_of closed

theorem inverse_property :
    ¬ Partial.InverseProperty (fun a b c => Odbas.Powers.Defined a b ∧ (a : ℝ) ^ (b : ℝ) = c : ℚ → ℚ → ℚ → Prop) :=
  Partial.not_inverseProperty_of closed

theorem nilpotent :
    ¬ Partial.Nilpotent (fun a b c => Odbas.Powers.Defined a b ∧ (a : ℝ) ^ (b : ℝ) = c : ℚ → ℚ → ℚ → Prop) :=
  Partial.not_nilpotent_of closed

theorem solvable :
    ¬ Partial.Solvable (fun a b c => Odbas.Powers.Defined a b ∧ (a : ℝ) ^ (b : ℝ) = c : ℚ → ℚ → ℚ → Prop) :=
  Partial.not_solvable_of closed

theorem simple :
    ¬ Partial.Simple (fun a b c => Odbas.Powers.Defined a b ∧ (a : ℝ) ^ (b : ℝ) = c : ℚ → ℚ → ℚ → Prop) :=
  Partial.not_simple_of closed

theorem left_regular :
    ¬ Partial.LeftRegular (fun a b c => Odbas.Powers.Defined a b ∧ (a : ℝ) ^ (b : ℝ) = c : ℚ → ℚ → ℚ → Prop) :=
  LeftRegular.not_of_unital well_defined right_unital idempotent

private theorem self_ne {x : ℝ} (d : Odbas.Powers.Defined x x) : x ^ x ≠ 0 := fun h => by
  rcases d with p | ⟨z, _⟩ | ⟨z, n, e⟩
  · exact (Real.rpow_pos_of_pos p x).ne' h
  · rw [z, Real.rpow_zero] at h; exact one_ne_zero h
  · rw [show x ^ x = x ^ (n : ℝ) by rw [← e], Real.rpow_intCast] at h; exact zpow_ne_zero n z h

theorem radicable :
    ¬ Partial.Radicable (fun a b c => Odbas.Powers.Defined a b ∧ (a : ℝ) ^ (b : ℝ) = c : ℚ → ℚ → ℚ → Prop) :=
  Radicable.Parts.not_square (a := 0) fun _ ⟨d, h⟩ => self_ne d (h.trans Rat.cast_zero)

end binary.rat.pow
