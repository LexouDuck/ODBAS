import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.DivMod
import Mathlib.Tactic.Ring
import Odbas.LeftRegular
import Odbas.NearMisses
import Odbas.Partial
import Odbas.Radicable
import Odbas.Repeats
import Odbas.Symmetries

/-! (ℕ, ÷) -/

namespace binary.nat.div
open Odbas

private theorem no (a c : Nat) : ¬ (fun a b c => b ≠ 0 ∧ b ∣ a ∧ a / b = c : Nat → Nat → Nat → Prop) a 0 c := fun h => h.1 rfl
private theorem o : (fun a b c => b ≠ 0 ∧ b ∣ a ∧ a / b = c : Nat → Nat → Nat → Prop) 1 1 1 := by norm_num
private theorem o0 : (fun a b c => b ≠ 0 ∧ b ∣ a ∧ a / b = c : Nat → Nat → Nat → Prop) 0 1 0 := by norm_num

theorem closed :
    ¬ Partial.Closed (fun a b c => b ≠ 0 ∧ b ∣ a ∧ a / b = c : Nat → Nat → Nat → Prop) :=
  Partial.not_closed no

theorem unital :
    ¬ Partial.Unital (fun a b c => b ≠ 0 ∧ b ∣ a ∧ a / b = c : Nat → Nat → Nat → Prop) :=
  Partial.unital_of_no_neutral (Partial.no_neutral no)

theorem left_unital :
    ¬ Partial.LeftUnital (fun a b c => b ≠ 0 ∧ b ∣ a ∧ a / b = c : Nat → Nat → Nat → Prop) :=
  Partial.not_leftUnital no

theorem right_unital :
    Partial.RightUnital (fun a b c => b ≠ 0 ∧ b ∣ a ∧ a / b = c : Nat → Nat → Nat → Prop) :=
  ⟨1, fun a => ⟨by decide, one_dvd a, Nat.div_one a⟩, fun e h => by
    have ⟨h, _, g⟩ := h e; exact g.symm.trans (Nat.div_self (Nat.pos_of_ne_zero h))⟩

theorem inversible :
    ¬ Partial.Inversible (fun a b c => b ≠ 0 ∧ b ∣ a ∧ a / b = c : Nat → Nat → Nat → Prop) :=
  Partial.inversible_of_no_neutral (Partial.no_neutral no)

theorem left_inversible :
    ¬ Partial.LeftInversible (fun a b c => b ≠ 0 ∧ b ∣ a ∧ a / b = c : Nat → Nat → Nat → Prop) :=
  Partial.leftInversible_of_no_neutral (Partial.no_neutral no)

theorem right_inversible :
    ¬ Partial.RightInversible (fun a b c => b ≠ 0 ∧ b ∣ a ∧ a / b = c : Nat → Nat → Nat → Prop) :=
  Partial.rightInversible_of_no_neutral (Partial.no_neutral no)

theorem weakly_inversible :
    ¬ Partial.WeaklyInversible (fun a b c => b ≠ 0 ∧ b ∣ a ∧ a / b = c : Nat → Nat → Nat → Prop) :=
  Partial.not_weaklyInversible no

theorem weakly_inversible_except :
    Partial.Except.WeaklyInversible (fun a b c => b ≠ 0 ∧ b ∣ a ∧ a / b = c : Nat → Nat → Nat → Prop) 0 :=
  ⟨1,
  .inr fun a _ => ⟨by decide, Nat.one_dvd a, Nat.div_one a⟩,
  fun a h => ⟨a, ⟨h, Nat.dvd_refl a, Nat.div_self (Nat.pos_of_ne_zero h)⟩, h, Nat.dvd_refl a, Nat.div_self (Nat.pos_of_ne_zero h)⟩⟩

theorem regular :
    ¬ Partial.Regular (fun a b c => b ≠ 0 ∧ b ∣ a ∧ a / b = c : Nat → Nat → Nat → Prop) :=
  Partial.not_regular no

theorem uniquely_regular :
    ¬ Partial.UniquelyRegular (fun a b c => b ≠ 0 ∧ b ∣ a ∧ a / b = c : Nat → Nat → Nat → Prop) :=
  Partial.not_uniquelyRegular no

theorem left_cancellative :
    ¬ Partial.LeftCancellative (fun a b c => b ≠ 0 ∧ b ∣ a ∧ a / b = c : Nat → Nat → Nat → Prop) :=
  fun h => absurd (h 0 1 2 0 (by norm_num) (by norm_num)) (by norm_num)

theorem left_cancellative_except :
    Partial.Except.LeftCancellative (fun a b c => b ≠ 0 ∧ b ∣ a ∧ a / b = c : Nat → Nat → Nat → Prop) 0 :=
  fun a b c x h _ _ ⟨_, d, e⟩ ⟨_, d', f⟩ => by
  have p := Nat.div_mul_cancel d
  have q := Nat.div_mul_cancel d'
  rw [e] at p; rw [f] at q
  have x0 : x ≠ 0 := fun z => h (by rw [← p, z, Nat.zero_mul])
  exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero x0) (p.trans q.symm)

theorem right_cancellative :
    Partial.RightCancellative (fun a b c => b ≠ 0 ∧ b ∣ a ∧ a / b = c : Nat → Nat → Nat → Prop) :=
  by
  rintro a b c x ⟨_, hb, rfl⟩ ⟨_, hc, e⟩
  rw [← Nat.div_mul_cancel hb, ← e, Nat.div_mul_cancel hc]

theorem associative :
    ¬ Partial.Associative (fun a b c => b ≠ 0 ∧ b ∣ a ∧ a / b = c : Nat → Nat → Nat → Prop) :=
  fun h => absurd (h 0 1 2 0) (by norm_num)

theorem flexible :
    ¬ Partial.Flexible (fun a b c => b ≠ 0 ∧ b ∣ a ∧ a / b = c : Nat → Nat → Nat → Prop) :=
  fun h => absurd (h 2 1 1) (by norm_num)

theorem commutative :
    ¬ Partial.Commutative (fun a b c => b ≠ 0 ∧ b ∣ a ∧ a / b = c : Nat → Nat → Nat → Prop) :=
  Partial.not_commutative no o0

theorem centerless :
    ¬ Partial.Centerless (fun a b c => b ≠ 0 ∧ b ∣ a ∧ a / b = c : Nat → Nat → Nat → Prop) :=
  Partial.centerless_of_no_neutral (Partial.no_neutral no)

theorem anticommutative :
    ¬ Partial.Anticommutative (fun a b c => b ≠ 0 ∧ b ∣ a ∧ a / b = c : Nat → Nat → Nat → Prop) :=
  Partial.anticommutative_of_no_neutral (Partial.no_neutral no)

theorem left_anticommutative :
    ¬ Partial.LeftAnticommutative (fun a b c => b ≠ 0 ∧ b ∣ a ∧ a / b = c : Nat → Nat → Nat → Prop) :=
  Partial.leftAnticommutative_of_no_neutral (Partial.no_neutral no)

theorem right_anticommutative :
    ¬ Partial.RightAnticommutative (fun a b c => b ≠ 0 ∧ b ∣ a ∧ a / b = c : Nat → Nat → Nat → Prop) :=
  Partial.rightAnticommutative_of_no_neutral (Partial.no_neutral no)

theorem absorbant :
    ¬ Partial.Absorbant (fun a b c => b ≠ 0 ∧ b ∣ a ∧ a / b = c : Nat → Nat → Nat → Prop) :=
  Partial.not_absorbant no

theorem left_absorbant :
    ¬ Partial.LeftAbsorbant (fun a b c => b ≠ 0 ∧ b ∣ a ∧ a / b = c : Nat → Nat → Nat → Prop) :=
  Partial.not_leftAbsorbant no

theorem left_absorbant_where_defined :
    Partial.WhereDefined.LeftAbsorbant (fun a b c => b ≠ 0 ∧ b ∣ a ∧ a / b = c : Nat → Nat → Nat → Prop) :=
  ⟨0, ⟨1, 0, by decide⟩, fun a _ ⟨_, _, e⟩ =>
  e.symm.trans (Nat.zero_div a)⟩

theorem right_absorbant :
    ¬ Partial.RightAbsorbant (fun a b c => b ≠ 0 ∧ b ∣ a ∧ a / b = c : Nat → Nat → Nat → Prop) :=
  fun ⟨z, h⟩ => by have ⟨h0, _, e⟩ := h 0; exact h0 (by simpa using e.symm)

theorem idempotent :
    ¬ Partial.Idempotent (fun a b c => b ≠ 0 ∧ b ∣ a ∧ a / b = c : Nat → Nat → Nat → Prop) :=
  Partial.not_idempotent no

theorem conservative :
    ¬ Partial.Conservative (fun a b c => b ≠ 0 ∧ b ∣ a ∧ a / b = c : Nat → Nat → Nat → Prop) :=
  Partial.not_conservative no

theorem unipotent :
    ¬ Partial.Unipotent (fun a b c => b ≠ 0 ∧ b ∣ a ∧ a / b = c : Nat → Nat → Nat → Prop) :=
  Partial.not_unipotent no o

theorem unipotent_where_defined :
    Partial.WhereDefined.Unipotent (fun a b c => b ≠ 0 ∧ b ∣ a ∧ a / b = c : Nat → Nat → Nat → Prop) :=
  fun a b _ _ ⟨h, _, e⟩ ⟨k, _, f⟩ =>
  e.symm.trans ((Nat.div_self (Nat.pos_of_ne_zero h)).trans (Nat.div_self (Nat.pos_of_ne_zero k)).symm |>.trans f)

theorem periodic :
    ¬ Partial.Periodic (fun a b c => b ≠ 0 ∧ b ∣ a ∧ a / b = c : Nat → Nat → Nat → Prop) :=
  Partial.periodic_of_no_neutral (Partial.no_neutral no)

theorem left_zeropotent :
    ¬ Partial.LeftZeropotent (fun a b c => b ≠ 0 ∧ b ∣ a ∧ a / b = c : Nat → Nat → Nat → Prop) :=
  fun h => absurd (h 1 0 0) (by norm_num)

theorem right_zeropotent :
    ¬ Partial.RightZeropotent (fun a b c => b ≠ 0 ∧ b ∣ a ∧ a / b = c : Nat → Nat → Nat → Prop) :=
  Partial.not_rightZeropotent no o

theorem right_zeropotent_where_defined :
    Partial.WhereDefined.RightZeropotent (fun a b c => b ≠ 0 ∧ b ∣ a ∧ a / b = c : Nat → Nat → Nat → Prop) :=
  fun a b x v ⟨h, _, e⟩ ⟨_, d, f⟩ => by
  rw [Nat.div_self (Nat.pos_of_ne_zero h)] at e
  subst e; rw [← f, Nat.dvd_one.mp d]

theorem well_defined :
    Partial.WellDefined (fun a b c => b ≠ 0 ∧ b ∣ a ∧ a / b = c : Nat → Nat → Nat → Prop) :=
  by rintro a b c d x y rfl rfl ⟨_, _, h⟩ ⟨_, _, g⟩; exact h.symm.trans g

theorem left_unar :
    ¬ Partial.LeftUnar (fun a b c => b ≠ 0 ∧ b ∣ a ∧ a / b = c : Nat → Nat → Nat → Prop) :=
  Partial.not_leftUnar no o

theorem right_unar :
    ¬ Partial.RightUnar (fun a b c => b ≠ 0 ∧ b ∣ a ∧ a / b = c : Nat → Nat → Nat → Prop) :=
  fun h => absurd (h 1 0 1 0) (by norm_num)

theorem left_zero :
    ¬ Partial.LeftZero (fun a b c => b ≠ 0 ∧ b ∣ a ∧ a / b = c : Nat → Nat → Nat → Prop) :=
  Partial.not_leftZero no

theorem right_zero :
    ¬ Partial.RightZero (fun a b c => b ≠ 0 ∧ b ∣ a ∧ a / b = c : Nat → Nat → Nat → Prop) :=
  Partial.not_rightZero no

theorem left_autodistributive :
    ¬ Partial.LeftAutodistributive (fun a b c => b ≠ 0 ∧ b ∣ a ∧ a / b = c : Nat → Nat → Nat → Prop) :=
  fun h => absurd (h 0 1 1 0) (by norm_num)

theorem right_autodistributive :
    ¬ Partial.RightAutodistributive (fun a b c => b ≠ 0 ∧ b ∣ a ∧ a / b = c : Nat → Nat → Nat → Prop) :=
  fun h => absurd (h 2 0 1 0) (by norm_num)

theorem power_associative :
    ¬ Partial.PowerAssociative (fun a b c => b ≠ 0 ∧ b ∣ a ∧ a / b = c : Nat → Nat → Nat → Prop) :=
  fun h => absurd (h 2 0 1 2) (by norm_num [Partial.Power])

theorem moufang :
    ¬ Partial.Moufang (fun a b c => b ≠ 0 ∧ b ∣ a ∧ a / b = c : Nat → Nat → Nat → Prop) :=
  fun h => absurd (h 2 1 1 1) (by norm_num)

theorem left_alternative :
    ¬ Partial.LeftAlternative (fun a b c => b ≠ 0 ∧ b ∣ a ∧ a / b = c : Nat → Nat → Nat → Prop) :=
  fun h => absurd (h 2 2 2) (by norm_num)

theorem right_alternative :
    ¬ Partial.RightAlternative (fun a b c => b ≠ 0 ∧ b ∣ a ∧ a / b = c : Nat → Nat → Nat → Prop) :=
  fun h => absurd (h 2 1 1) (by norm_num)

theorem left_semimedial :
    ¬ Partial.LeftSemimedial (fun a b c => b ≠ 0 ∧ b ∣ a ∧ a / b = c : Nat → Nat → Nat → Prop) :=
  fun h => absurd (h 1 2 2 1) (by norm_num)

theorem right_semimedial :
    ¬ Partial.RightSemimedial (fun a b c => b ≠ 0 ∧ b ∣ a ∧ a / b = c : Nat → Nat → Nat → Prop) :=
  fun h => absurd (h 2 0 1 0) (by norm_num)

theorem medial :
    ¬ Partial.Medial (fun a b c => b ≠ 0 ∧ b ∣ a ∧ a / b = c : Nat → Nat → Nat → Prop) :=
  fun h => absurd (h 0 1 2 2 0) (by norm_num)

theorem jordan_identity :
    Partial.JordanIdentity (fun a b c => b ≠ 0 ∧ b ∣ a ∧ a / b = c : Nat → Nat → Nat → Prop) :=
  fun a b v => by
  constructor
  · rintro ⟨x, y, ⟨hb, d, rfl⟩, ⟨ha, _, rfl⟩, ⟨_, _, rfl⟩⟩
    exact ⟨1, b, ⟨ha, dvd_refl a, Nat.div_self (Nat.pos_of_ne_zero ha)⟩, ⟨one_ne_zero, one_dvd b, Nat.div_one b⟩, hb, d,
      by rw [Nat.div_self (Nat.pos_of_ne_zero ha), Nat.div_one]⟩
  · rintro ⟨x, y, ⟨ha, _, rfl⟩, ⟨_, _, rfl⟩, ⟨hb, d, rfl⟩⟩
    rw [Nat.div_self (Nat.pos_of_ne_zero ha), Nat.div_one] at *
    exact ⟨a / b, 1, ⟨hb, d, rfl⟩, ⟨ha, dvd_refl a, Nat.div_self (Nat.pos_of_ne_zero ha)⟩, one_ne_zero, one_dvd _, Nat.div_one _⟩

theorem central :
    ¬ Partial.Central (fun a b c => b ≠ 0 ∧ b ∣ a ∧ a / b = c : Nat → Nat → Nat → Prop) :=
  Partial.not_central no

theorem left_divisible :
    ¬ Partial.LeftDivisible (fun a b c => b ≠ 0 ∧ b ∣ a ∧ a / b = c : Nat → Nat → Nat → Prop) :=
  Partial.not_leftDivisible no

theorem left_divisible_except :
    Partial.Except.LeftDivisible (fun a b c => b ≠ 0 ∧ b ∣ a ∧ a / b = c : Nat → Nat → Nat → Prop) 0 :=
  fun a b h _ => ⟨b * a, ⟨h, Nat.dvd_mul_left a b, Nat.mul_div_cancel b (Nat.pos_of_ne_zero h)⟩,
  fun x ⟨_, d, e⟩ => by rw [← e]; exact (Nat.div_mul_cancel d).symm⟩

theorem right_divisible :
    ¬ Partial.RightDivisible (fun a b c => b ≠ 0 ∧ b ∣ a ∧ a / b = c : Nat → Nat → Nat → Prop) :=
  fun h => by obtain ⟨y, ⟨_, _, e⟩, _⟩ := h 0 1; simp at e

theorem left_involutory :
    ¬ Partial.LeftInvolutory (fun a b c => b ≠ 0 ∧ b ∣ a ∧ a / b = c : Nat → Nat → Nat → Prop) :=
  Repeats.not_closed closed

theorem left_involutory_where_defined :
    Partial.WhereDefined.LeftInvolutory (fun a b c => b ≠ 0 ∧ b ∣ a ∧ a / b = c : Nat → Nat → Nat → Prop) :=
  fun a b x v ⟨b0, ⟨c, h⟩, e⟩ ⟨x0, _, i⟩ => by
    subst h; rw [Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero b0)] at e; subst e
    rw [Nat.mul_div_cancel _ (Nat.pos_of_ne_zero x0)] at i; exact i.symm

theorem torsion_free :
    ¬ Partial.TorsionFree (fun a b c => b ≠ 0 ∧ b ∣ a ∧ a / b = c : Nat → Nat → Nat → Prop) :=
  Repeats.not_unital well_defined unital

theorem diassociative :
    ¬ Partial.Diassociative (fun a b c => b ≠ 0 ∧ b ∣ a ∧ a / b = c : Nat → Nat → Nat → Prop) :=
  Repeats.not_flexible flexible

theorem functionally_complete :
    ¬ Partial.FunctionallyComplete (fun a b c => b ≠ 0 ∧ b ∣ a ∧ a / b = c : Nat → Nat → Nat → Prop) :=
  Repeats.not_complete_of (z := 0) (b := 1) (fun _ h => absurd rfl h.1) one_ne_zero

theorem semisymmetric :
    ¬ Partial.Semisymmetric (fun a b c => b ≠ 0 ∧ b ∣ a ∧ a / b = c : Nat → Nat → Nat → Prop) :=
  Partial.not_semisymmetric_of closed

theorem inverse_property :
    ¬ Partial.InverseProperty (fun a b c => b ≠ 0 ∧ b ∣ a ∧ a / b = c : Nat → Nat → Nat → Prop) :=
  Partial.not_inverseProperty_of closed

theorem nilpotent :
    ¬ Partial.Nilpotent (fun a b c => b ≠ 0 ∧ b ∣ a ∧ a / b = c : Nat → Nat → Nat → Prop) :=
  Partial.not_nilpotent_of closed

theorem solvable :
    ¬ Partial.Solvable (fun a b c => b ≠ 0 ∧ b ∣ a ∧ a / b = c : Nat → Nat → Nat → Prop) :=
  Partial.not_solvable_of closed

theorem simple : ¬ Partial.Simple (fun a b c => b ≠ 0 ∧ b ∣ a ∧ a / b = c : Nat → Nat → Nat → Prop) :=
  Partial.not_simple_of closed

theorem left_regular :
    ¬ Partial.LeftRegular (fun a b c => b ≠ 0 ∧ b ∣ a ∧ a / b = c : Nat → Nat → Nat → Prop) :=
  LeftRegular.not_of_unital well_defined right_unital idempotent

theorem radicable :
    ¬ Partial.Radicable (fun a b c => b ≠ 0 ∧ b ∣ a ∧ a / b = c : Nat → Nat → Nat → Prop) :=
  Radicable.Parts.not_square (a := 0) fun x ⟨b, e⟩ => b (by simpa using e)

theorem rigid : ¬ Partial.Rigid (fun a b c => b ≠ 0 ∧ b ∣ a ∧ a / b = c : Nat → Nat → Nat → Prop) :=
  Symmetries.nat_div

end binary.nat.div
