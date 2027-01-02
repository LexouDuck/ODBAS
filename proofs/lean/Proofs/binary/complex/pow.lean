import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Tactic.NormNum
import Odbas.LeftRegular
import Odbas.Powers
import Odbas.Radicable
import Odbas.Repeats
import Proofs.binary.nat.pow

/-! (ℂ, ^) -/

namespace binary.complex.pow
open Odbas

/-- The operation, to be written shorter. -/
private abbrev op : ℂ → ℂ → ℂ → Prop := (fun a b c => (a ≠ 0 ∨ b = 0 ∨ 0 < b.re) ∧ a ^ b = c : ℂ → ℂ → ℂ → Prop)
private theorem part : Part.Among op Nat.pow Nat.cast where
  injective h := Nat.cast_injective h
  same m n c := by
    have e : (m : ℂ) ^ (n : ℂ) = ((m ^ n : ℕ) : ℂ) := by rw [Complex.cpow_natCast]; push_cast; rfl
    constructor
    · rintro ⟨_, h⟩; exact h.symm.trans e
    · rintro rfl
      refine ⟨?_, e⟩
      rcases Nat.eq_zero_or_pos n with rfl | h
      · exact .inr (.inl Nat.cast_zero)
      · exact .inr (.inr (by rw [Complex.natCast_re]; exact Nat.cast_pos.mpr h))
private theorem one_left (a c : ℂ) (h : op 1 a c) : c = 1 := h.2.symm.trans (Complex.one_cpow a)
private theorem to_one (a : ℂ) : op a 1 a := ⟨.inr (.inr (by norm_num)), Complex.cpow_one a⟩
private theorem zero (a c : ℂ) (h : op a 0 c) : c = 1 := h.2.symm.trans (Complex.cpow_zero a)
private theorem no_left (e : ℂ) : ¬ ∀ a, op e a a := fun h => zero_ne_one (zero e 0 (h 0))
private theorem no (e : ℂ) : ¬ Partial.Neutral op e := fun n => no_left e fun a => (n a).2
/-- 1 is the only e such that a ^ e = a for all a: e and i say enough. -/
private theorem only (e : ℂ) (h : ∀ a, op a e a) : e = 1 := by
  have h1 := (h (Complex.exp 1)).2
  rw [Complex.cpow_def_of_ne_zero (Complex.exp_ne_zero 1),
    Complex.log_exp (by simp [Real.pi_pos]) (by simp [Real.pi_pos.le]), one_mul] at h1
  have h2 := (h Complex.I).2
  rw [Complex.cpow_def_of_ne_zero Complex.I_ne_zero, Complex.log_I] at h2
  have re : e.re = 1 := by
    have := congrArg norm h1; rw [Complex.norm_exp, Complex.norm_exp] at this
    exact Real.exp_injective this
  have im : e.im = 0 := by
    have := congrArg norm h2; rw [Complex.norm_exp, Complex.norm_I] at this
    have := (Real.exp_eq_one_iff _).mp this
    simp [Complex.mul_re] at this
    exact this
  exact Complex.ext re im

theorem left_cancellative :
    ¬ Partial.LeftCancellative (fun a b c => (a ≠ 0 ∨ b = 0 ∨ 0 < b.re) ∧ a ^ b = c : ℂ → ℂ → ℂ → Prop) :=
  Part.leftCancellative_among part binary.nat.pow.left_cancellative

theorem right_cancellative :
    ¬ Partial.RightCancellative (fun a b c => (a ≠ 0 ∨ b = 0 ∨ 0 < b.re) ∧ a ^ b = c : ℂ → ℂ → ℂ → Prop) :=
  Part.rightCancellative_among part binary.nat.pow.right_cancellative

theorem associative :
    ¬ Partial.Associative (fun a b c => (a ≠ 0 ∨ b = 0 ∨ 0 < b.re) ∧ a ^ b = c : ℂ → ℂ → ℂ → Prop) :=
  Part.associative_among part binary.nat.pow.associative

theorem flexible :
    ¬ Partial.Flexible (fun a b c => (a ≠ 0 ∨ b = 0 ∨ 0 < b.re) ∧ a ^ b = c : ℂ → ℂ → ℂ → Prop) :=
  Part.flexible_among part binary.nat.pow.flexible

theorem commutative :
    ¬ Partial.Commutative (fun a b c => (a ≠ 0 ∨ b = 0 ∨ 0 < b.re) ∧ a ^ b = c : ℂ → ℂ → ℂ → Prop) :=
  Part.commutative_among part binary.nat.pow.commutative

theorem idempotent :
    ¬ Partial.Idempotent (fun a b c => (a ≠ 0 ∨ b = 0 ∨ 0 < b.re) ∧ a ^ b = c : ℂ → ℂ → ℂ → Prop) :=
  Part.idempotent_among part binary.nat.pow.idempotent

theorem conservative :
    ¬ Partial.Conservative (fun a b c => (a ≠ 0 ∨ b = 0 ∨ 0 < b.re) ∧ a ^ b = c : ℂ → ℂ → ℂ → Prop) :=
  Part.conservative_among part binary.nat.pow.conservative

theorem unipotent :
    ¬ Partial.Unipotent (fun a b c => (a ≠ 0 ∨ b = 0 ∨ 0 < b.re) ∧ a ^ b = c : ℂ → ℂ → ℂ → Prop) :=
  Part.unipotent_among part binary.nat.pow.unipotent

theorem left_zeropotent :
    ¬ Partial.LeftZeropotent (fun a b c => (a ≠ 0 ∨ b = 0 ∨ 0 < b.re) ∧ a ^ b = c : ℂ → ℂ → ℂ → Prop) :=
  Part.leftZeropotent_among part binary.nat.pow.left_zeropotent

theorem right_zeropotent :
    ¬ Partial.RightZeropotent (fun a b c => (a ≠ 0 ∨ b = 0 ∨ 0 < b.re) ∧ a ^ b = c : ℂ → ℂ → ℂ → Prop) :=
  Part.rightZeropotent_among part binary.nat.pow.right_zeropotent

theorem left_unar :
    ¬ Partial.LeftUnar (fun a b c => (a ≠ 0 ∨ b = 0 ∨ 0 < b.re) ∧ a ^ b = c : ℂ → ℂ → ℂ → Prop) :=
  Part.leftUnar_among part binary.nat.pow.left_unar

theorem right_unar :
    ¬ Partial.RightUnar (fun a b c => (a ≠ 0 ∨ b = 0 ∨ 0 < b.re) ∧ a ^ b = c : ℂ → ℂ → ℂ → Prop) :=
  Part.rightUnar_among part binary.nat.pow.right_unar

theorem left_zero :
    ¬ Partial.LeftZero (fun a b c => (a ≠ 0 ∨ b = 0 ∨ 0 < b.re) ∧ a ^ b = c : ℂ → ℂ → ℂ → Prop) :=
  Part.leftZero_among part binary.nat.pow.left_zero

theorem right_zero :
    ¬ Partial.RightZero (fun a b c => (a ≠ 0 ∨ b = 0 ∨ 0 < b.re) ∧ a ^ b = c : ℂ → ℂ → ℂ → Prop) :=
  Part.rightZero_among part binary.nat.pow.right_zero

theorem left_autodistributive :
    ¬ Partial.LeftAutodistributive (fun a b c => (a ≠ 0 ∨ b = 0 ∨ 0 < b.re) ∧ a ^ b = c : ℂ → ℂ → ℂ → Prop) :=
  Part.leftAutodistributive_among part binary.nat.pow.left_autodistributive

theorem right_autodistributive :
    ¬ Partial.RightAutodistributive (fun a b c => (a ≠ 0 ∨ b = 0 ∨ 0 < b.re) ∧ a ^ b = c : ℂ → ℂ → ℂ → Prop) :=
  Part.rightAutodistributive_among part binary.nat.pow.right_autodistributive

theorem power_associative :
    ¬ Partial.PowerAssociative (fun a b c => (a ≠ 0 ∨ b = 0 ∨ 0 < b.re) ∧ a ^ b = c : ℂ → ℂ → ℂ → Prop) :=
  Part.powerAssociative_among part binary.nat.pow.power_associative

theorem moufang :
    ¬ Partial.Moufang (fun a b c => (a ≠ 0 ∨ b = 0 ∨ 0 < b.re) ∧ a ^ b = c : ℂ → ℂ → ℂ → Prop) :=
  Part.moufang_among part binary.nat.pow.moufang

theorem left_alternative :
    ¬ Partial.LeftAlternative (fun a b c => (a ≠ 0 ∨ b = 0 ∨ 0 < b.re) ∧ a ^ b = c : ℂ → ℂ → ℂ → Prop) :=
  Part.leftAlternative_among part binary.nat.pow.left_alternative

theorem right_alternative :
    ¬ Partial.RightAlternative (fun a b c => (a ≠ 0 ∨ b = 0 ∨ 0 < b.re) ∧ a ^ b = c : ℂ → ℂ → ℂ → Prop) :=
  Part.rightAlternative_among part binary.nat.pow.right_alternative

theorem left_semimedial :
    ¬ Partial.LeftSemimedial (fun a b c => (a ≠ 0 ∨ b = 0 ∨ 0 < b.re) ∧ a ^ b = c : ℂ → ℂ → ℂ → Prop) :=
  Part.leftSemimedial_among part binary.nat.pow.left_semimedial

theorem right_semimedial :
    ¬ Partial.RightSemimedial (fun a b c => (a ≠ 0 ∨ b = 0 ∨ 0 < b.re) ∧ a ^ b = c : ℂ → ℂ → ℂ → Prop) :=
  Part.rightSemimedial_among part binary.nat.pow.right_semimedial

theorem medial :
    ¬ Partial.Medial (fun a b c => (a ≠ 0 ∨ b = 0 ∨ 0 < b.re) ∧ a ^ b = c : ℂ → ℂ → ℂ → Prop) :=
  Part.medial_among part binary.nat.pow.medial

theorem jordan_identity :
    ¬ Partial.JordanIdentity (fun a b c => (a ≠ 0 ∨ b = 0 ∨ 0 < b.re) ∧ a ^ b = c : ℂ → ℂ → ℂ → Prop) :=
  Part.jordanIdentity_among part binary.nat.pow.jordan_identity

theorem central :
    ¬ Partial.Central (fun a b c => (a ≠ 0 ∨ b = 0 ∨ 0 < b.re) ∧ a ^ b = c : ℂ → ℂ → ℂ → Prop) :=
  Part.central_among part binary.nat.pow.central

theorem unital :
    ¬ Partial.Unital (fun a b c => (a ≠ 0 ∨ b = 0 ∨ 0 < b.re) ∧ a ^ b = c : ℂ → ℂ → ℂ → Prop) :=
  Partial.unital_of_no_neutral no

theorem centerless :
    ¬ Partial.Centerless (fun a b c => (a ≠ 0 ∨ b = 0 ∨ 0 < b.re) ∧ a ^ b = c : ℂ → ℂ → ℂ → Prop) :=
  Partial.centerless_of_no_neutral no

theorem inversible :
    ¬ Partial.Inversible (fun a b c => (a ≠ 0 ∨ b = 0 ∨ 0 < b.re) ∧ a ^ b = c : ℂ → ℂ → ℂ → Prop) :=
  Partial.inversible_of_no_neutral no

theorem left_inversible :
    ¬ Partial.LeftInversible (fun a b c => (a ≠ 0 ∨ b = 0 ∨ 0 < b.re) ∧ a ^ b = c : ℂ → ℂ → ℂ → Prop) :=
  Partial.leftInversible_of_no_neutral no

theorem right_inversible :
    ¬ Partial.RightInversible (fun a b c => (a ≠ 0 ∨ b = 0 ∨ 0 < b.re) ∧ a ^ b = c : ℂ → ℂ → ℂ → Prop) :=
  Partial.rightInversible_of_no_neutral no

theorem anticommutative :
    ¬ Partial.Anticommutative (fun a b c => (a ≠ 0 ∨ b = 0 ∨ 0 < b.re) ∧ a ^ b = c : ℂ → ℂ → ℂ → Prop) :=
  Partial.anticommutative_of_no_neutral no

theorem left_anticommutative :
    ¬ Partial.LeftAnticommutative (fun a b c => (a ≠ 0 ∨ b = 0 ∨ 0 < b.re) ∧ a ^ b = c : ℂ → ℂ → ℂ → Prop) :=
  Partial.leftAnticommutative_of_no_neutral no

theorem right_anticommutative :
    ¬ Partial.RightAnticommutative (fun a b c => (a ≠ 0 ∨ b = 0 ∨ 0 < b.re) ∧ a ^ b = c : ℂ → ℂ → ℂ → Prop) :=
  Partial.rightAnticommutative_of_no_neutral no

theorem periodic :
    ¬ Partial.Periodic (fun a b c => (a ≠ 0 ∨ b = 0 ∨ 0 < b.re) ∧ a ^ b = c : ℂ → ℂ → ℂ → Prop) :=
  Partial.periodic_of_no_neutral no

theorem left_unital :
    ¬ Partial.LeftUnital (fun a b c => (a ≠ 0 ∨ b = 0 ∨ 0 < b.re) ∧ a ^ b = c : ℂ → ℂ → ℂ → Prop) :=
  fun ⟨e, h, _⟩ => no_left e h

theorem closed :
    ¬ Partial.Closed (fun a b c => (a ≠ 0 ∨ b = 0 ∨ 0 < b.re) ∧ a ^ b = c : ℂ → ℂ → ℂ → Prop) :=
  fun h => by
  obtain ⟨c, h, _⟩ := h 0 (-1)
  rcases h with h | h | h
  · exact h rfl
  · norm_num at h
  · norm_num at h

theorem well_defined :
    Partial.WellDefined (fun a b c => (a ≠ 0 ∨ b = 0 ∨ 0 < b.re) ∧ a ^ b = c : ℂ → ℂ → ℂ → Prop) :=
  by
  rintro a b c d x y rfl rfl ⟨_, h⟩ ⟨_, k⟩; exact h.symm.trans k

theorem right_unital :
    Partial.RightUnital (fun a b c => (a ≠ 0 ∨ b = 0 ∨ 0 < b.re) ∧ a ^ b = c : ℂ → ℂ → ℂ → Prop) :=
  ⟨1, to_one, only⟩

theorem weakly_inversible :
    ¬ Partial.WeaklyInversible (fun a b c => (a ≠ 0 ∨ b = 0 ∨ 0 < b.re) ∧ a ^ b = c : ℂ → ℂ → ℂ → Prop) :=
  fun ⟨e, h, i⟩ => by
  rcases h with h | h
  · exact no_left e h
  · obtain rfl := only e h
    -- nothing but 1 is 1 to the power of 0
    obtain ⟨b, h1, h2⟩ := i 0
    have b0 : b = 0 := by
      by_contra b0
      have := h1.2; rw [Complex.zero_cpow b0] at this; exact zero_ne_one this
    subst b0
    obtain ⟨b, h1, h2⟩ := i 2
    -- from 2 ^ b = 1, b is on the vertical axis, and from b ^ 2 = 1, it is ±1
    have h2 := h2.2
    rw [show (2 : ℂ) = ((2 : ℕ) : ℂ) by norm_num, Complex.cpow_natCast] at h2
    rw [sq] at h2
    rcases mul_self_eq_one_iff.mp h2 with rfl | rfl
    · have h1 := h1.2; norm_num at h1
    · have h1 := h1.2; rw [Complex.cpow_neg_one] at h1; norm_num at h1

theorem regular :
    ¬ Partial.Regular (fun a b c => (a ≠ 0 ∨ b = 0 ∨ 0 < b.re) ∧ a ^ b = c : ℂ → ℂ → ℂ → Prop) :=
  fun h => by
  obtain ⟨x, y, _, h⟩ := h 0; exact zero_ne_one (zero y 0 h)

theorem uniquely_regular :
    ¬ Partial.UniquelyRegular (fun a b c => (a ≠ 0 ∨ b = 0 ∨ 0 < b.re) ∧ a ^ b = c : ℂ → ℂ → ℂ → Prop) :=
  fun h => by
  obtain ⟨x, ⟨⟨y, _, h⟩, _⟩, _⟩ := h 0; exact zero_ne_one (zero y 0 h)

theorem left_absorbant :
    Partial.LeftAbsorbant (fun a b c => (a ≠ 0 ∨ b = 0 ∨ 0 < b.re) ∧ a ^ b = c : ℂ → ℂ → ℂ → Prop) :=
  ⟨1, fun a => ⟨.inl one_ne_zero, Complex.one_cpow a⟩⟩

theorem absorbant :
    ¬ Partial.Absorbant (fun a b c => (a ≠ 0 ∨ b = 0 ∨ 0 < b.re) ∧ a ^ b = c : ℂ → ℂ → ℂ → Prop) :=
  fun ⟨z, h⟩ => by
  obtain rfl := one_left z z (h 1).1
  have h := (h 2).1.2; norm_num at h

theorem right_absorbant :
    ¬ Partial.RightAbsorbant (fun a b c => (a ≠ 0 ∨ b = 0 ∨ 0 < b.re) ∧ a ^ b = c : ℂ → ℂ → ℂ → Prop) :=
  fun ⟨z, h⟩ => by
  obtain rfl := one_left z z (h 1)
  have h := (h 2).2; norm_num at h

theorem left_divisible :
    ¬ Partial.LeftDivisible (fun a b c => (a ≠ 0 ∨ b = 0 ∨ 0 < b.re) ∧ a ^ b = c : ℂ → ℂ → ℂ → Prop) :=
  fun h => by
  obtain ⟨x, h, _⟩ := h 0 0; exact zero_ne_one (zero x 0 h)

theorem right_divisible :
    ¬ Partial.RightDivisible (fun a b c => (a ≠ 0 ∨ b = 0 ∨ 0 < b.re) ∧ a ^ b = c : ℂ → ℂ → ℂ → Prop) :=
  fun h => by
  obtain ⟨x, h, _⟩ := h 1 0; exact zero_ne_one (one_left x 0 h)

theorem left_involutory :
    ¬ Partial.LeftInvolutory (fun a b c => (a ≠ 0 ∨ b = 0 ∨ 0 < b.re) ∧ a ^ b = c : ℂ → ℂ → ℂ → Prop) :=
  Repeats.not_closed closed

theorem torsion_free :
    ¬ Partial.TorsionFree (fun a b c => (a ≠ 0 ∨ b = 0 ∨ 0 < b.re) ∧ a ^ b = c : ℂ → ℂ → ℂ → Prop) :=
  Repeats.not_unital well_defined unital

theorem diassociative :
    ¬ Partial.Diassociative (fun a b c => (a ≠ 0 ∨ b = 0 ∨ 0 < b.re) ∧ a ^ b = c : ℂ → ℂ → ℂ → Prop) :=
  Repeats.not_flexible flexible

theorem functionally_complete :
    ¬ Partial.FunctionallyComplete (fun a b c => (a ≠ 0 ∨ b = 0 ∨ 0 < b.re) ∧ a ^ b = c : ℂ → ℂ → ℂ → Prop) :=
  Repeats.not_complete_of (z := 1) (b := 0) (fun v h => by have := h.2; simp at this; exact this.symm) zero_ne_one

theorem semisymmetric :
    ¬ Partial.Semisymmetric (fun a b c => (a ≠ 0 ∨ b = 0 ∨ 0 < b.re) ∧ a ^ b = c : ℂ → ℂ → ℂ → Prop) :=
  Partial.not_semisymmetric_of closed

theorem inverse_property :
    ¬ Partial.InverseProperty (fun a b c => (a ≠ 0 ∨ b = 0 ∨ 0 < b.re) ∧ a ^ b = c : ℂ → ℂ → ℂ → Prop) :=
  Partial.not_inverseProperty_of closed

theorem nilpotent :
    ¬ Partial.Nilpotent (fun a b c => (a ≠ 0 ∨ b = 0 ∨ 0 < b.re) ∧ a ^ b = c : ℂ → ℂ → ℂ → Prop) :=
  Partial.not_nilpotent_of closed

theorem solvable :
    ¬ Partial.Solvable (fun a b c => (a ≠ 0 ∨ b = 0 ∨ 0 < b.re) ∧ a ^ b = c : ℂ → ℂ → ℂ → Prop) :=
  Partial.not_solvable_of closed

theorem simple :
    ¬ Partial.Simple (fun a b c => (a ≠ 0 ∨ b = 0 ∨ 0 < b.re) ∧ a ^ b = c : ℂ → ℂ → ℂ → Prop) :=
  Partial.not_simple_of closed

theorem left_regular :
    ¬ Partial.LeftRegular (fun a b c => (a ≠ 0 ∨ b = 0 ∨ 0 < b.re) ∧ a ^ b = c : ℂ → ℂ → ℂ → Prop) :=
  LeftRegular.not_of_unital well_defined right_unital idempotent

theorem radicable :
    ¬ Partial.Radicable (fun a b c => (a ≠ 0 ∨ b = 0 ∨ 0 < b.re) ∧ a ^ b = c : ℂ → ℂ → ℂ → Prop) :=
  Radicable.Parts.not_square (a := 0) fun x ⟨_, h⟩ => by
    obtain ⟨z, n⟩ := (Complex.cpow_eq_zero_iff _ _).mp h
    exact n z

end binary.complex.pow
