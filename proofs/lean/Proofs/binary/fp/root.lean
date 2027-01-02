import Mathlib.Algebra.Field.ZMod
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.NormNum
import Odbas.LeftRegular
import Odbas.NearMisses
import Odbas.Partial
import Odbas.Radicable
import Odbas.Repeats

/-! (𝔽ₚ, √) -/

namespace binary.fp.root
open Odbas
variable (p : ℕ) [Fact p.Prime]
set_option linter.unusedSectionVars false

set_option maxRecDepth 4000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 2000
private instance : Fact (Nat.Prime 5) := ⟨by decide⟩
private instance : Fact (Nat.Prime 11) := ⟨by decide⟩
private theorem no : ∀ a c : ZMod 5, ¬ (fun a b c => b ≠ 0 ∧ c ^ b.val = a ∧ ∀ d, d ^ b.val = a → d = c : ZMod 5 → ZMod 5 → ZMod 5 → Prop) a 0 c := by decide
private theorem o : (fun a b c => b ≠ 0 ∧ c ^ b.val = a ∧ ∀ d, d ^ b.val = a → d = c : ZMod 5 → ZMod 5 → ZMod 5 → Prop) 1 1 1 := by decide
private theorem o0 : (fun a b c => b ≠ 0 ∧ c ^ b.val = a ∧ ∀ d, d ^ b.val = a → d = c : ZMod 5 → ZMod 5 → ZMod 5 → Prop) 0 1 0 := by decide

theorem closed :
    ¬ ∀ (p : ℕ) [Fact p.Prime], Partial.Closed (fun a b c => b ≠ 0 ∧ c ^ b.val = a ∧ ∀ d, d ^ b.val = a → d = c : ZMod p → ZMod p → ZMod p → Prop) :=
  fun h => Partial.not_closed no (h 5)

theorem unital :
    ¬ ∀ (p : ℕ) [Fact p.Prime], Partial.Unital (fun a b c => b ≠ 0 ∧ c ^ b.val = a ∧ ∀ d, d ^ b.val = a → d = c : ZMod p → ZMod p → ZMod p → Prop) :=
  fun h => Partial.unital_of_no_neutral (Partial.no_neutral no) (h 5)

theorem left_unital :
    ¬ ∀ (p : ℕ) [Fact p.Prime], Partial.LeftUnital (fun a b c => b ≠ 0 ∧ c ^ b.val = a ∧ ∀ d, d ^ b.val = a → d = c : ZMod p → ZMod p → ZMod p → Prop) :=
  fun h => Partial.not_leftUnital no (h 5)

theorem right_unital :
    Partial.RightUnital (fun a b c => b ≠ 0 ∧ c ^ b.val = a ∧ ∀ d, d ^ b.val = a → d = c : ZMod p → ZMod p → ZMod p → Prop) :=
  ⟨1, fun a => by
    have one : (1 : ZMod p).val = 1 := ZMod.val_one p
    exact ⟨one_ne_zero, by rw [one, pow_one], fun d h => by rwa [one, pow_one] at h⟩,
  fun e h => by
    have e0 := (h 1).1
    -- the powers of a generator g of the group of units are all different up to p − 1
    obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
    have hk : (g : ZMod p) ^ e.val = g := (h g).2.1
    have k0 : e.val ≠ 0 := fun z => e0 ((ZMod.val_eq_zero e).mp z)
    have : g ^ (e.val - 1) = 1 := by
      have : g ^ (e.val - 1) * g = 1 * g := by
        rw [← pow_succ, Nat.sub_add_cancel (Nat.pos_of_ne_zero k0), one_mul]
        exact Units.ext (by push_cast; exact hk)
      exact mul_right_cancel this
    have d := orderOf_dvd_of_pow_eq_one this
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, ZMod.card_units] at d
    have := Nat.eq_zero_of_dvd_of_lt d (by have := ZMod.val_lt e; omega)
    rw [← ZMod.natCast_zmod_val e, show e.val = 1 by omega, Nat.cast_one]⟩

theorem inversible :
    ¬ ∀ (p : ℕ) [Fact p.Prime], Partial.Inversible (fun a b c => b ≠ 0 ∧ c ^ b.val = a ∧ ∀ d, d ^ b.val = a → d = c : ZMod p → ZMod p → ZMod p → Prop) :=
  fun h => Partial.inversible_of_no_neutral (Partial.no_neutral no) (h 5)

theorem left_inversible :
    ¬ ∀ (p : ℕ) [Fact p.Prime], Partial.LeftInversible (fun a b c => b ≠ 0 ∧ c ^ b.val = a ∧ ∀ d, d ^ b.val = a → d = c : ZMod p → ZMod p → ZMod p → Prop) :=
  fun h => Partial.leftInversible_of_no_neutral (Partial.no_neutral no) (h 5)

theorem right_inversible :
    ¬ ∀ (p : ℕ) [Fact p.Prime], Partial.RightInversible (fun a b c => b ≠ 0 ∧ c ^ b.val = a ∧ ∀ d, d ^ b.val = a → d = c : ZMod p → ZMod p → ZMod p → Prop) :=
  fun h => Partial.rightInversible_of_no_neutral (Partial.no_neutral no) (h 5)

theorem weakly_inversible :
    ¬ ∀ (p : ℕ) [Fact p.Prime], Partial.WeaklyInversible (fun a b c => b ≠ 0 ∧ c ^ b.val = a ∧ ∀ d, d ^ b.val = a → d = c : ZMod p → ZMod p → ZMod p → Prop) :=
  fun h => Partial.not_weaklyInversible no (h 5)

theorem regular :
    ¬ ∀ (p : ℕ) [Fact p.Prime], Partial.Regular (fun a b c => b ≠ 0 ∧ c ^ b.val = a ∧ ∀ d, d ^ b.val = a → d = c : ZMod p → ZMod p → ZMod p → Prop) :=
  fun h => Partial.not_regular no (h 5)

theorem uniquely_regular :
    ¬ ∀ (p : ℕ) [Fact p.Prime], Partial.UniquelyRegular (fun a b c => b ≠ 0 ∧ c ^ b.val = a ∧ ∀ d, d ^ b.val = a → d = c : ZMod p → ZMod p → ZMod p → Prop) :=
  fun h => Partial.not_uniquelyRegular no (h 5)

theorem left_cancellative :
    ¬ ∀ (p : ℕ) [Fact p.Prime], Partial.LeftCancellative (fun a b c => b ≠ 0 ∧ c ^ b.val = a ∧ ∀ d, d ^ b.val = a → d = c : ZMod p → ZMod p → ZMod p → Prop) :=
  fun h => absurd (h 5 0 1 2 0) (by decide)

theorem right_cancellative :
    Partial.RightCancellative (fun a b c => b ≠ 0 ∧ c ^ b.val = a ∧ ∀ d, d ^ b.val = a → d = c : ZMod p → ZMod p → ZMod p → Prop) :=
  by
  rintro a b c x ⟨_, h, _⟩ ⟨_, g, _⟩; exact h.symm.trans g

theorem associative :
    ¬ ∀ (p : ℕ) [Fact p.Prime], Partial.Associative (fun a b c => b ≠ 0 ∧ c ^ b.val = a ∧ ∀ d, d ^ b.val = a → d = c : ZMod p → ZMod p → ZMod p → Prop) :=
  fun h => absurd (h 5 0 1 2 0) (by decide)

theorem flexible :
    ¬ ∀ (p : ℕ) [Fact p.Prime], Partial.Flexible (fun a b c => b ≠ 0 ∧ c ^ b.val = a ∧ ∀ d, d ^ b.val = a → d = c : ZMod p → ZMod p → ZMod p → Prop) :=
  fun h => absurd (h 5 3 1 2) (by decide)

theorem commutative :
    ¬ ∀ (p : ℕ) [Fact p.Prime], Partial.Commutative (fun a b c => b ≠ 0 ∧ c ^ b.val = a ∧ ∀ d, d ^ b.val = a → d = c : ZMod p → ZMod p → ZMod p → Prop) :=
  fun h => Partial.not_commutative no o0 (h 5)

theorem centerless :
    ¬ ∀ (p : ℕ) [Fact p.Prime], Partial.Centerless (fun a b c => b ≠ 0 ∧ c ^ b.val = a ∧ ∀ d, d ^ b.val = a → d = c : ZMod p → ZMod p → ZMod p → Prop) :=
  fun h => Partial.centerless_of_no_neutral (Partial.no_neutral no) (h 5)

theorem anticommutative :
    ¬ ∀ (p : ℕ) [Fact p.Prime], Partial.Anticommutative (fun a b c => b ≠ 0 ∧ c ^ b.val = a ∧ ∀ d, d ^ b.val = a → d = c : ZMod p → ZMod p → ZMod p → Prop) :=
  fun h => Partial.anticommutative_of_no_neutral (Partial.no_neutral no) (h 5)

theorem left_anticommutative :
    ¬ ∀ (p : ℕ) [Fact p.Prime], Partial.LeftAnticommutative (fun a b c => b ≠ 0 ∧ c ^ b.val = a ∧ ∀ d, d ^ b.val = a → d = c : ZMod p → ZMod p → ZMod p → Prop) :=
  fun h => Partial.leftAnticommutative_of_no_neutral (Partial.no_neutral no) (h 5)

theorem right_anticommutative :
    ¬ ∀ (p : ℕ) [Fact p.Prime], Partial.RightAnticommutative (fun a b c => b ≠ 0 ∧ c ^ b.val = a ∧ ∀ d, d ^ b.val = a → d = c : ZMod p → ZMod p → ZMod p → Prop) :=
  fun h => Partial.rightAnticommutative_of_no_neutral (Partial.no_neutral no) (h 5)

theorem absorbant :
    ¬ ∀ (p : ℕ) [Fact p.Prime], Partial.Absorbant (fun a b c => b ≠ 0 ∧ c ^ b.val = a ∧ ∀ d, d ^ b.val = a → d = c : ZMod p → ZMod p → ZMod p → Prop) :=
  fun h => Partial.not_absorbant no (h 5)

theorem left_absorbant :
    ¬ ∀ (p : ℕ) [Fact p.Prime], Partial.LeftAbsorbant (fun a b c => b ≠ 0 ∧ c ^ b.val = a ∧ ∀ d, d ^ b.val = a → d = c : ZMod p → ZMod p → ZMod p → Prop) :=
  fun h => Partial.not_leftAbsorbant no (h 5)

theorem left_absorbant_where_defined :
    ∀ (p : ℕ) [Fact p.Prime], Partial.WhereDefined.LeftAbsorbant (fun a b c => b ≠ 0 ∧ c ^ b.val = a ∧ ∀ d, d ^ b.val = a → d = c : ZMod p → ZMod p → ZMod p → Prop) :=
  fun p _ => ⟨0, ⟨1, 0, one_ne_zero, by simp [ZMod.val_one], fun d h => by simpa [ZMod.val_one] using h⟩,
  fun a v ⟨h, e, _⟩ => (pow_eq_zero_iff (mt (ZMod.val_eq_zero a).mp h)).mp e⟩

theorem right_absorbant :
    ¬ ∀ (p : ℕ) [Fact p.Prime], Partial.RightAbsorbant (fun a b c => b ≠ 0 ∧ c ^ b.val = a ∧ ∀ d, d ^ b.val = a → d = c : ZMod p → ZMod p → ZMod p → Prop) :=
  fun h => absurd (h 5) (by decide)

theorem idempotent :
    ¬ ∀ (p : ℕ) [Fact p.Prime], Partial.Idempotent (fun a b c => b ≠ 0 ∧ c ^ b.val = a ∧ ∀ d, d ^ b.val = a → d = c : ZMod p → ZMod p → ZMod p → Prop) :=
  fun h => Partial.not_idempotent no (h 5)

theorem conservative :
    ¬ ∀ (p : ℕ) [Fact p.Prime], Partial.Conservative (fun a b c => b ≠ 0 ∧ c ^ b.val = a ∧ ∀ d, d ^ b.val = a → d = c : ZMod p → ZMod p → ZMod p → Prop) :=
  fun h => Partial.not_conservative no (h 5)

theorem unipotent :
    ¬ ∀ (p : ℕ) [Fact p.Prime], Partial.Unipotent (fun a b c => b ≠ 0 ∧ c ^ b.val = a ∧ ∀ d, d ^ b.val = a → d = c : ZMod p → ZMod p → ZMod p → Prop) :=
  fun h => Partial.not_unipotent no o (h 5)

theorem periodic :
    ¬ ∀ (p : ℕ) [Fact p.Prime], Partial.Periodic (fun a b c => b ≠ 0 ∧ c ^ b.val = a ∧ ∀ d, d ^ b.val = a → d = c : ZMod p → ZMod p → ZMod p → Prop) :=
  fun h => Partial.periodic_of_no_neutral (Partial.no_neutral no) (h 5)

theorem left_zeropotent :
    ¬ ∀ (p : ℕ) [Fact p.Prime], Partial.LeftZeropotent (fun a b c => b ≠ 0 ∧ c ^ b.val = a ∧ ∀ d, d ^ b.val = a → d = c : ZMod p → ZMod p → ZMod p → Prop) :=
  fun h => absurd (h 5 1 0 0) (by decide)

theorem right_zeropotent :
    ¬ ∀ (p : ℕ) [Fact p.Prime], Partial.RightZeropotent (fun a b c => b ≠ 0 ∧ c ^ b.val = a ∧ ∀ d, d ^ b.val = a → d = c : ZMod p → ZMod p → ZMod p → Prop) :=
  fun h => Partial.not_rightZeropotent no o (h 5)

theorem well_defined :
    Partial.WellDefined (fun a b c => b ≠ 0 ∧ c ^ b.val = a ∧ ∀ d, d ^ b.val = a → d = c : ZMod p → ZMod p → ZMod p → Prop) :=
  by
  rintro a b c d x y rfl rfl ⟨_, h, _⟩ ⟨_, _, g⟩; exact g x h

theorem left_unar :
    ¬ ∀ (p : ℕ) [Fact p.Prime], Partial.LeftUnar (fun a b c => b ≠ 0 ∧ c ^ b.val = a ∧ ∀ d, d ^ b.val = a → d = c : ZMod p → ZMod p → ZMod p → Prop) :=
  fun h => Partial.not_leftUnar no o (h 5)

theorem right_unar :
    ¬ ∀ (p : ℕ) [Fact p.Prime], Partial.RightUnar (fun a b c => b ≠ 0 ∧ c ^ b.val = a ∧ ∀ d, d ^ b.val = a → d = c : ZMod p → ZMod p → ZMod p → Prop) :=
  fun h => absurd (h 5 1 0 1 0) (by decide)

theorem left_zero :
    ¬ ∀ (p : ℕ) [Fact p.Prime], Partial.LeftZero (fun a b c => b ≠ 0 ∧ c ^ b.val = a ∧ ∀ d, d ^ b.val = a → d = c : ZMod p → ZMod p → ZMod p → Prop) :=
  fun h => Partial.not_leftZero no (h 5)

theorem right_zero :
    ¬ ∀ (p : ℕ) [Fact p.Prime], Partial.RightZero (fun a b c => b ≠ 0 ∧ c ^ b.val = a ∧ ∀ d, d ^ b.val = a → d = c : ZMod p → ZMod p → ZMod p → Prop) :=
  fun h => Partial.not_rightZero no (h 5)

theorem left_autodistributive :
    ¬ ∀ (p : ℕ) [Fact p.Prime], Partial.LeftAutodistributive (fun a b c => b ≠ 0 ∧ c ^ b.val = a ∧ ∀ d, d ^ b.val = a → d = c : ZMod p → ZMod p → ZMod p → Prop) :=
  fun h => absurd (h 5 0 1 1 0) (by decide)

theorem right_autodistributive :
    ¬ ∀ (p : ℕ) [Fact p.Prime], Partial.RightAutodistributive (fun a b c => b ≠ 0 ∧ c ^ b.val = a ∧ ∀ d, d ^ b.val = a → d = c : ZMod p → ZMod p → ZMod p → Prop) :=
  fun h => absurd (h 5 2 0 1 0) (by decide)

theorem power_associative :
    ¬ ∀ (p : ℕ) [Fact p.Prime], Partial.PowerAssociative (fun a b c => b ≠ 0 ∧ c ^ b.val = a ∧ ∀ d, d ^ b.val = a → d = c : ZMod p → ZMod p → ZMod p → Prop) :=
  fun h => absurd (h 5 3 0 1 3) (by simp only [Partial.Power]; decide)

theorem moufang :
    ¬ ∀ (p : ℕ) [Fact p.Prime], Partial.Moufang (fun a b c => b ≠ 0 ∧ c ^ b.val = a ∧ ∀ d, d ^ b.val = a → d = c : ZMod p → ZMod p → ZMod p → Prop) :=
  fun h => absurd (h 5 2 1 3 2) (by decide)

theorem left_alternative :
    ¬ ∀ (p : ℕ) [Fact p.Prime], Partial.LeftAlternative (fun a b c => b ≠ 0 ∧ c ^ b.val = a ∧ ∀ d, d ^ b.val = a → d = c : ZMod p → ZMod p → ZMod p → Prop) :=
  fun h => absurd (h 5 2 3 3) (by decide)

theorem right_alternative :
    ¬ ∀ (p : ℕ) [Fact p.Prime], Partial.RightAlternative (fun a b c => b ≠ 0 ∧ c ^ b.val = a ∧ ∀ d, d ^ b.val = a → d = c : ZMod p → ZMod p → ZMod p → Prop) :=
  fun h => absurd (h 5 2 0 0) (by decide)

theorem left_semimedial :
    ¬ ∀ (p : ℕ) [Fact p.Prime], Partial.LeftSemimedial (fun a b c => b ≠ 0 ∧ c ^ b.val = a ∧ ∀ d, d ^ b.val = a → d = c : ZMod p → ZMod p → ZMod p → Prop) :=
  fun h => absurd (h 5 1 2 3 1) (by decide)

theorem right_semimedial :
    ¬ ∀ (p : ℕ) [Fact p.Prime], Partial.RightSemimedial (fun a b c => b ≠ 0 ∧ c ^ b.val = a ∧ ∀ d, d ^ b.val = a → d = c : ZMod p → ZMod p → ZMod p → Prop) :=
  fun h => absurd (h 5 3 1 1 1) (by decide)

theorem medial :
    ¬ ∀ (p : ℕ) [Fact p.Prime], Partial.Medial (fun a b c => b ≠ 0 ∧ c ^ b.val = a ∧ ∀ d, d ^ b.val = a → d = c : ZMod p → ZMod p → ZMod p → Prop) :=
  fun h => absurd (h 5 1 1 2 3 1) (by decide)

theorem jordan_identity :
    ¬ ∀ (p : ℕ) [Fact p.Prime], Partial.JordanIdentity (fun a b c => b ≠ 0 ∧ c ^ b.val = a ∧ ∀ d, d ^ b.val = a → d = c : ZMod p → ZMod p → ZMod p → Prop) :=
  fun h => absurd (h 11 3 1 4) (by decide)

theorem central :
    ¬ ∀ (p : ℕ) [Fact p.Prime], Partial.Central (fun a b c => b ≠ 0 ∧ c ^ b.val = a ∧ ∀ d, d ^ b.val = a → d = c : ZMod p → ZMod p → ZMod p → Prop) :=
  fun h => Partial.not_central no (h 5)

theorem left_divisible :
    ¬ ∀ (p : ℕ) [Fact p.Prime], Partial.LeftDivisible (fun a b c => b ≠ 0 ∧ c ^ b.val = a ∧ ∀ d, d ^ b.val = a → d = c : ZMod p → ZMod p → ZMod p → Prop) :=
  fun h => Partial.not_leftDivisible no (h 5)

theorem right_divisible :
    ¬ ∀ (p : ℕ) [Fact p.Prime], Partial.RightDivisible (fun a b c => b ≠ 0 ∧ c ^ b.val = a ∧ ∀ d, d ^ b.val = a → d = c : ZMod p → ZMod p → ZMod p → Prop) :=
  fun h => absurd (h 5) (by decide)

theorem left_involutory :
    ¬ ∀ (p : ℕ) [Fact p.Prime], Partial.LeftInvolutory (fun a b c => b ≠ 0 ∧ c ^ b.val = a ∧ ∀ d, d ^ b.val = a → d = c : ZMod p → ZMod p → ZMod p → Prop) :=
  fun h => closed fun p _ => by
    have := h p
    exact fun a b => (this a b).imp fun _ k => k.1

theorem torsion_free :
    ¬ ∀ (p : ℕ) [Fact p.Prime], Partial.TorsionFree (fun a b c => b ≠ 0 ∧ c ^ b.val = a ∧ ∀ d, d ^ b.val = a → d = c : ZMod p → ZMod p → ZMod p → Prop) :=
  fun h => unital fun p _ => by
    have := h p
    exact Classical.not_not.mp fun u => Repeats.not_unital (well_defined p) u this

theorem diassociative :
    ¬ ∀ (p : ℕ) [Fact p.Prime], Partial.Diassociative (fun a b c => b ≠ 0 ∧ c ^ b.val = a ∧ ∀ d, d ^ b.val = a → d = c : ZMod p → ZMod p → ZMod p → Prop) :=
  fun h => flexible fun p _ => by
    have := h p
    exact Classical.not_not.mp fun u => Repeats.not_flexible u this

theorem functionally_complete :
    ∀ (p : ℕ) [Fact p.Prime], ¬ Partial.FunctionallyComplete (fun a b c => b ≠ 0 ∧ c ^ b.val = a ∧ ∀ d, d ^ b.val = a → d = c : ZMod p → ZMod p → ZMod p → Prop) :=
  fun p _ => Repeats.not_complete_of (z := 0) (b := 1) (fun _ h => absurd rfl h.1) one_ne_zero

theorem semisymmetric :
    ¬ ∀ (p : ℕ) [Fact p.Prime], Partial.Semisymmetric (fun a b c => b ≠ 0 ∧ c ^ b.val = a ∧ ∀ d, d ^ b.val = a → d = c : ZMod p → ZMod p → ZMod p → Prop) :=
  fun h => closed fun p _ => by
    obtain h := h p
    exact Classical.byContradiction fun n => Partial.not_semisymmetric_of n h

theorem inverse_property :
    ¬ ∀ (p : ℕ) [Fact p.Prime], Partial.InverseProperty (fun a b c => b ≠ 0 ∧ c ^ b.val = a ∧ ∀ d, d ^ b.val = a → d = c : ZMod p → ZMod p → ZMod p → Prop) :=
  fun h => closed fun p _ => by
    obtain h := h p
    exact Classical.byContradiction fun n => Partial.not_inverseProperty_of n h

theorem nilpotent :
    ¬ ∀ (p : ℕ) [Fact p.Prime], Partial.Nilpotent (fun a b c => b ≠ 0 ∧ c ^ b.val = a ∧ ∀ d, d ^ b.val = a → d = c : ZMod p → ZMod p → ZMod p → Prop) :=
  fun h => closed fun p _ => by
    obtain h := h p
    exact Classical.byContradiction fun n => Partial.not_nilpotent_of n h

theorem solvable :
    ¬ ∀ (p : ℕ) [Fact p.Prime], Partial.Solvable (fun a b c => b ≠ 0 ∧ c ^ b.val = a ∧ ∀ d, d ^ b.val = a → d = c : ZMod p → ZMod p → ZMod p → Prop) :=
  fun h => closed fun p _ => by
    obtain h := h p
    exact Classical.byContradiction fun n => Partial.not_solvable_of n h

theorem simple :
    ¬ ∀ (p : ℕ) [Fact p.Prime], Partial.Simple (fun a b c => b ≠ 0 ∧ c ^ b.val = a ∧ ∀ d, d ^ b.val = a → d = c : ZMod p → ZMod p → ZMod p → Prop) :=
  fun h => closed fun p _ => by
    obtain h := h p
    exact Classical.byContradiction fun n => Partial.not_simple_of n h

theorem left_regular :
    ¬ ∀ (p : ℕ) [Fact p.Prime], Partial.LeftRegular (fun a b c => b ≠ 0 ∧ c ^ b.val = a ∧ ∀ d, d ^ b.val = a → d = c : ZMod p → ZMod p → ZMod p → Prop) :=
  fun h => by
  exact LeftRegular.not_of (well_defined 5) (a := 2) (b := 1) (v := 2) (by decide) (by decide) (h 5)

private instance : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩

theorem radicable :
    ¬ ∀ (p : ℕ) [Fact p.Prime], Partial.Radicable (fun a b c => b ≠ 0 ∧ c ^ b.val = a ∧ ∀ d, d ^ b.val = a → d = c : ZMod p → ZMod p → ZMod p → Prop) :=
  fun h => Radicable.Parts.not_square (a := (2 : ZMod 3)) (by decide) (h 3)

end binary.fp.root
