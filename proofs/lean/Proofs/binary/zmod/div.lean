import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Odbas.LeftRegular
import Odbas.NearMisses
import Odbas.Partial
import Odbas.Radicable
import Odbas.Repeats
import Odbas.Symmetries

/-! (ℤ/nℤ, ÷) -/

namespace binary.zmod.div
open Odbas
variable (n : ℕ) [NeZero n]
set_option linter.unusedSectionVars false

private theorem no : ∀ a c : ZMod 5, ¬ (fun a b c => c * b = a ∧ ∀ d, d * b = a → d = c : ZMod 5 → ZMod 5 → ZMod 5 → Prop) a 0 c := by decide
private theorem o : (fun a b c => c * b = a ∧ ∀ d, d * b = a → d = c : ZMod 5 → ZMod 5 → ZMod 5 → Prop) 1 1 1 := by decide
private theorem o0 : (fun a b c => c * b = a ∧ ∀ d, d * b = a → d = c : ZMod 5 → ZMod 5 → ZMod 5 → Prop) 0 1 0 := by decide

/-- There is exactly one result when b has an inverse. -/
private theorem unit (a b c : ZMod n) : (fun a b c => c * b = a ∧ ∀ d, d * b = a → d = c : ZMod n → ZMod n → ZMod n → Prop) a b c ↔ IsUnit b ∧ c * b = a := by
  constructor
  · rintro ⟨h, u⟩
    refine ⟨?_, h⟩
    have inj : Function.Injective (· * b) := fun x y (e : x * b = y * b) => by
      have := u (c + (x - y)) (by linear_combination h + e)
      linear_combination this
    obtain ⟨x, hx⟩ := Finite.injective_iff_surjective.mp inj 1
    exact IsUnit.of_mul_eq_one x (by rw [mul_comm]; exact hx)
  · rintro ⟨u, h⟩
    exact ⟨h, fun d g => u.mul_right_cancel (g.trans h.symm)⟩
private theorem swap : Partial.Medial (fun a b c => c * b = a ∧ ∀ d, d * b = a → d = c : ZMod n → ZMod n → ZMod n → Prop) := by
  have half : ∀ a b c d v : ZMod n, (∃ x y, (fun a b c => c * b = a ∧ ∀ d, d * b = a → d = c : ZMod n → ZMod n → ZMod n → Prop) a b x ∧ (fun a b c => c * b = a ∧ ∀ d, d * b = a → d = c : ZMod n → ZMod n → ZMod n → Prop) c d y ∧ (fun a b c => c * b = a ∧ ∀ d, d * b = a → d = c : ZMod n → ZMod n → ZMod n → Prop) x y v) →
      ∃ x y, (fun a b c => c * b = a ∧ ∀ d, d * b = a → d = c : ZMod n → ZMod n → ZMod n → Prop) a c x ∧ (fun a b c => c * b = a ∧ ∀ d, d * b = a → d = c : ZMod n → ZMod n → ZMod n → Prop) b d y ∧ (fun a b c => c * b = a ∧ ∀ d, d * b = a → d = c : ZMod n → ZMod n → ZMod n → Prop) x y v := by
    rintro a b c d v ⟨x, y, h1, h2, h3⟩
    obtain ⟨ub, h1⟩ := (unit n _ _ _).mp h1; obtain ⟨ud, h2⟩ := (unit n _ _ _).mp h2
    obtain ⟨uy, h3⟩ := (unit n _ _ _).mp h3
    obtain ⟨d', hd⟩ := ud.exists_right_inv
    have ud' : IsUnit d' := IsUnit.of_mul_eq_one d (by rw [mul_comm]; exact hd)
    refine ⟨v * (b * d'), b * d', (unit n _ _ _).mpr ?_, (unit n _ _ _).mpr ?_, (unit n _ _ _).mpr ?_⟩
    · exact ⟨by rw [← h2]; exact uy.mul ud, by linear_combination h1 + b * h3 - v * b * d' * h2 + v * b * y * hd⟩
    · exact ⟨ud, by linear_combination b * hd⟩
    · exact ⟨ub.mul ud', rfl⟩
  exact fun a b c d v => ⟨half a b c d v, half a c b d v⟩

theorem closed :
    ¬ ∀ (n : ℕ) [NeZero n], Partial.Closed (fun a b c => c * b = a ∧ ∀ d, d * b = a → d = c : ZMod n → ZMod n → ZMod n → Prop) :=
  fun h => Partial.not_closed no (h 5)

theorem unital :
    ¬ ∀ (n : ℕ) [NeZero n], Partial.Unital (fun a b c => c * b = a ∧ ∀ d, d * b = a → d = c : ZMod n → ZMod n → ZMod n → Prop) :=
  fun h => Partial.unital_of_no_neutral (Partial.no_neutral no) (h 5)

theorem left_unital :
    ¬ ∀ (n : ℕ) [NeZero n], Partial.LeftUnital (fun a b c => c * b = a ∧ ∀ d, d * b = a → d = c : ZMod n → ZMod n → ZMod n → Prop) :=
  fun h => Partial.not_leftUnital no (h 5)

theorem right_unital :
    Partial.RightUnital (fun a b c => c * b = a ∧ ∀ d, d * b = a → d = c : ZMod n → ZMod n → ZMod n → Prop) :=
  ⟨1, fun a => (unit n a 1 a).mpr ⟨isUnit_one, mul_one a⟩, fun e h => by
    have := ((unit n 1 e 1).mp (h 1)).2; rwa [one_mul] at this⟩

theorem inversible :
    ¬ ∀ (n : ℕ) [NeZero n], Partial.Inversible (fun a b c => c * b = a ∧ ∀ d, d * b = a → d = c : ZMod n → ZMod n → ZMod n → Prop) :=
  fun h => Partial.inversible_of_no_neutral (Partial.no_neutral no) (h 5)

theorem left_inversible :
    ¬ ∀ (n : ℕ) [NeZero n], Partial.LeftInversible (fun a b c => c * b = a ∧ ∀ d, d * b = a → d = c : ZMod n → ZMod n → ZMod n → Prop) :=
  fun h => Partial.leftInversible_of_no_neutral (Partial.no_neutral no) (h 5)

theorem right_inversible :
    ¬ ∀ (n : ℕ) [NeZero n], Partial.RightInversible (fun a b c => c * b = a ∧ ∀ d, d * b = a → d = c : ZMod n → ZMod n → ZMod n → Prop) :=
  fun h => Partial.rightInversible_of_no_neutral (Partial.no_neutral no) (h 5)

theorem weakly_inversible :
    ¬ ∀ (n : ℕ) [NeZero n], Partial.WeaklyInversible (fun a b c => c * b = a ∧ ∀ d, d * b = a → d = c : ZMod n → ZMod n → ZMod n → Prop) :=
  fun h => Partial.not_weaklyInversible no (h 5)

theorem regular :
    ¬ ∀ (n : ℕ) [NeZero n], Partial.Regular (fun a b c => c * b = a ∧ ∀ d, d * b = a → d = c : ZMod n → ZMod n → ZMod n → Prop) :=
  fun h => Partial.not_regular no (h 5)

theorem uniquely_regular :
    ¬ ∀ (n : ℕ) [NeZero n], Partial.UniquelyRegular (fun a b c => c * b = a ∧ ∀ d, d * b = a → d = c : ZMod n → ZMod n → ZMod n → Prop) :=
  fun h => Partial.not_uniquelyRegular no (h 5)

theorem left_cancellative :
    ¬ ∀ (n : ℕ) [NeZero n], Partial.LeftCancellative (fun a b c => c * b = a ∧ ∀ d, d * b = a → d = c : ZMod n → ZMod n → ZMod n → Prop) :=
  fun h => absurd (h 5 0 1 2 0) (by decide)

theorem right_cancellative :
    Partial.RightCancellative (fun a b c => c * b = a ∧ ∀ d, d * b = a → d = c : ZMod n → ZMod n → ZMod n → Prop) :=
  by
  rintro a b c x ⟨h, _⟩ ⟨g, _⟩; exact h.symm.trans g

theorem associative :
    ¬ ∀ (n : ℕ) [NeZero n], Partial.Associative (fun a b c => c * b = a ∧ ∀ d, d * b = a → d = c : ZMod n → ZMod n → ZMod n → Prop) :=
  fun h => absurd (h 5 1 1 2 3) (by decide)

theorem flexible :
    ¬ ∀ (n : ℕ) [NeZero n], Partial.Flexible (fun a b c => c * b = a ∧ ∀ d, d * b = a → d = c : ZMod n → ZMod n → ZMod n → Prop) :=
  fun h => absurd (h 5 2 1 1) (by decide)

theorem commutative :
    ¬ ∀ (n : ℕ) [NeZero n], Partial.Commutative (fun a b c => c * b = a ∧ ∀ d, d * b = a → d = c : ZMod n → ZMod n → ZMod n → Prop) :=
  fun h => Partial.not_commutative no o0 (h 5)

theorem centerless :
    ¬ ∀ (n : ℕ) [NeZero n], Partial.Centerless (fun a b c => c * b = a ∧ ∀ d, d * b = a → d = c : ZMod n → ZMod n → ZMod n → Prop) :=
  fun h => Partial.centerless_of_no_neutral (Partial.no_neutral no) (h 5)

theorem anticommutative :
    ¬ ∀ (n : ℕ) [NeZero n], Partial.Anticommutative (fun a b c => c * b = a ∧ ∀ d, d * b = a → d = c : ZMod n → ZMod n → ZMod n → Prop) :=
  fun h => Partial.anticommutative_of_no_neutral (Partial.no_neutral no) (h 5)

theorem left_anticommutative :
    ¬ ∀ (n : ℕ) [NeZero n], Partial.LeftAnticommutative (fun a b c => c * b = a ∧ ∀ d, d * b = a → d = c : ZMod n → ZMod n → ZMod n → Prop) :=
  fun h => Partial.leftAnticommutative_of_no_neutral (Partial.no_neutral no) (h 5)

theorem right_anticommutative :
    ¬ ∀ (n : ℕ) [NeZero n], Partial.RightAnticommutative (fun a b c => c * b = a ∧ ∀ d, d * b = a → d = c : ZMod n → ZMod n → ZMod n → Prop) :=
  fun h => Partial.rightAnticommutative_of_no_neutral (Partial.no_neutral no) (h 5)

theorem absorbant :
    ¬ ∀ (n : ℕ) [NeZero n], Partial.Absorbant (fun a b c => c * b = a ∧ ∀ d, d * b = a → d = c : ZMod n → ZMod n → ZMod n → Prop) :=
  fun h => Partial.not_absorbant no (h 5)

theorem left_absorbant :
    ¬ ∀ (n : ℕ) [NeZero n], Partial.LeftAbsorbant (fun a b c => c * b = a ∧ ∀ d, d * b = a → d = c : ZMod n → ZMod n → ZMod n → Prop) :=
  fun h => Partial.not_leftAbsorbant no (h 5)

theorem right_absorbant :
    ¬ ∀ (n : ℕ) [NeZero n], Partial.RightAbsorbant (fun a b c => c * b = a ∧ ∀ d, d * b = a → d = c : ZMod n → ZMod n → ZMod n → Prop) :=
  fun h => absurd (h 5) (by decide)

theorem idempotent :
    ¬ ∀ (n : ℕ) [NeZero n], Partial.Idempotent (fun a b c => c * b = a ∧ ∀ d, d * b = a → d = c : ZMod n → ZMod n → ZMod n → Prop) :=
  fun h => Partial.not_idempotent no (h 5)

theorem conservative :
    ¬ ∀ (n : ℕ) [NeZero n], Partial.Conservative (fun a b c => c * b = a ∧ ∀ d, d * b = a → d = c : ZMod n → ZMod n → ZMod n → Prop) :=
  fun h => Partial.not_conservative no (h 5)

theorem unipotent :
    ¬ ∀ (n : ℕ) [NeZero n], Partial.Unipotent (fun a b c => c * b = a ∧ ∀ d, d * b = a → d = c : ZMod n → ZMod n → ZMod n → Prop) :=
  fun h => Partial.not_unipotent no o (h 5)

theorem unipotent_where_defined :
    ∀ (n : ℕ) [NeZero n], Partial.WhereDefined.Unipotent (fun a b c => c * b = a ∧ ∀ d, d * b = a → d = c : ZMod n → ZMod n → ZMod n → Prop) :=
  fun _ _ a b _ _ ⟨_, e⟩ ⟨_, f⟩ =>
  (e 1 (one_mul a)).symm.trans (f 1 (one_mul b))

theorem periodic :
    ¬ ∀ (n : ℕ) [NeZero n], Partial.Periodic (fun a b c => c * b = a ∧ ∀ d, d * b = a → d = c : ZMod n → ZMod n → ZMod n → Prop) :=
  fun h => Partial.periodic_of_no_neutral (Partial.no_neutral no) (h 5)

theorem left_zeropotent :
    ¬ ∀ (n : ℕ) [NeZero n], Partial.LeftZeropotent (fun a b c => c * b = a ∧ ∀ d, d * b = a → d = c : ZMod n → ZMod n → ZMod n → Prop) :=
  fun h => absurd (h 5 1 0 0) (by decide)

theorem right_zeropotent :
    ¬ ∀ (n : ℕ) [NeZero n], Partial.RightZeropotent (fun a b c => c * b = a ∧ ∀ d, d * b = a → d = c : ZMod n → ZMod n → ZMod n → Prop) :=
  fun h => Partial.not_rightZeropotent no o (h 5)

theorem well_defined :
    Partial.WellDefined (fun a b c => c * b = a ∧ ∀ d, d * b = a → d = c : ZMod n → ZMod n → ZMod n → Prop) :=
  by
  rintro a b c d x y rfl rfl ⟨h, _⟩ ⟨_, g⟩; exact g x h

theorem left_unar :
    ¬ ∀ (n : ℕ) [NeZero n], Partial.LeftUnar (fun a b c => c * b = a ∧ ∀ d, d * b = a → d = c : ZMod n → ZMod n → ZMod n → Prop) :=
  fun h => Partial.not_leftUnar no o (h 5)

theorem right_unar :
    ¬ ∀ (n : ℕ) [NeZero n], Partial.RightUnar (fun a b c => c * b = a ∧ ∀ d, d * b = a → d = c : ZMod n → ZMod n → ZMod n → Prop) :=
  fun h => absurd (h 5 1 0 1 0) (by decide)

theorem left_zero :
    ¬ ∀ (n : ℕ) [NeZero n], Partial.LeftZero (fun a b c => c * b = a ∧ ∀ d, d * b = a → d = c : ZMod n → ZMod n → ZMod n → Prop) :=
  fun h => Partial.not_leftZero no (h 5)

theorem right_zero :
    ¬ ∀ (n : ℕ) [NeZero n], Partial.RightZero (fun a b c => c * b = a ∧ ∀ d, d * b = a → d = c : ZMod n → ZMod n → ZMod n → Prop) :=
  fun h => Partial.not_rightZero no (h 5)

theorem left_autodistributive :
    ¬ ∀ (n : ℕ) [NeZero n], Partial.LeftAutodistributive (fun a b c => c * b = a ∧ ∀ d, d * b = a → d = c : ZMod n → ZMod n → ZMod n → Prop) :=
  fun h => absurd (h 5 0 1 1 0) (by decide)

theorem right_autodistributive :
    ¬ ∀ (n : ℕ) [NeZero n], Partial.RightAutodistributive (fun a b c => c * b = a ∧ ∀ d, d * b = a → d = c : ZMod n → ZMod n → ZMod n → Prop) :=
  fun h => absurd (h 5 2 1 1 3) (by decide)

theorem power_associative :
    ¬ ∀ (n : ℕ) [NeZero n], Partial.PowerAssociative (fun a b c => c * b = a ∧ ∀ d, d * b = a → d = c : ZMod n → ZMod n → ZMod n → Prop) :=
  fun h => absurd (h 5 2 0 1 2) (by simp only [Partial.Power]; decide)

theorem moufang :
    ¬ ∀ (n : ℕ) [NeZero n], Partial.Moufang (fun a b c => c * b = a ∧ ∀ d, d * b = a → d = c : ZMod n → ZMod n → ZMod n → Prop) :=
  fun h => absurd (h 5 2 1 1 4) (by decide)

theorem left_alternative :
    ¬ ∀ (n : ℕ) [NeZero n], Partial.LeftAlternative (fun a b c => c * b = a ∧ ∀ d, d * b = a → d = c : ZMod n → ZMod n → ZMod n → Prop) :=
  fun h => absurd (h 5 1 2 3) (by decide)

theorem right_alternative :
    ¬ ∀ (n : ℕ) [NeZero n], Partial.RightAlternative (fun a b c => c * b = a ∧ ∀ d, d * b = a → d = c : ZMod n → ZMod n → ZMod n → Prop) :=
  fun h => absurd (h 5 2 1 4) (by decide)

theorem left_semimedial :
    Partial.LeftSemimedial (fun a b c => c * b = a ∧ ∀ d, d * b = a → d = c : ZMod n → ZMod n → ZMod n → Prop) :=
  fun a b c v => swap n a a b c v

theorem right_semimedial :
    Partial.RightSemimedial (fun a b c => c * b = a ∧ ∀ d, d * b = a → d = c : ZMod n → ZMod n → ZMod n → Prop) :=
  fun a b c v => swap n b c a a v

theorem medial :
    Partial.Medial (fun a b c => c * b = a ∧ ∀ d, d * b = a → d = c : ZMod n → ZMod n → ZMod n → Prop) :=
  swap n

theorem jordan_identity :
    Partial.JordanIdentity (fun a b c => c * b = a ∧ ∀ d, d * b = a → d = c : ZMod n → ZMod n → ZMod n → Prop) :=
  fun a b v => by
  constructor
  · rintro ⟨x, y, h1, h2, h3⟩
    have ⟨ua, e⟩ := (unit n _ _ _).mp h2
    obtain rfl : y = 1 := ua.mul_right_cancel (e.trans (one_mul a).symm)
    have ⟨_, e⟩ := (unit n _ _ _).mp h3
    rw [mul_one] at e; subst e
    exact ⟨1, b, h2, (unit n _ _ _).mpr ⟨isUnit_one, mul_one b⟩, h1⟩
  · rintro ⟨x, y, h1, h2, h3⟩
    have ⟨ua, e⟩ := (unit n _ _ _).mp h1
    obtain rfl : x = 1 := ua.mul_right_cancel (e.trans (one_mul a).symm)
    have ⟨_, e⟩ := (unit n _ _ _).mp h2
    rw [mul_one] at e; subst e
    exact ⟨v, 1, h3, h1, (unit n _ _ _).mpr ⟨isUnit_one, mul_one v⟩⟩

theorem central :
    ¬ ∀ (n : ℕ) [NeZero n], Partial.Central (fun a b c => c * b = a ∧ ∀ d, d * b = a → d = c : ZMod n → ZMod n → ZMod n → Prop) :=
  fun h => Partial.not_central no (h 5)

theorem left_divisible :
    ¬ ∀ (n : ℕ) [NeZero n], Partial.LeftDivisible (fun a b c => c * b = a ∧ ∀ d, d * b = a → d = c : ZMod n → ZMod n → ZMod n → Prop) :=
  fun h => Partial.not_leftDivisible no (h 5)

theorem right_divisible :
    ¬ ∀ (n : ℕ) [NeZero n], Partial.RightDivisible (fun a b c => c * b = a ∧ ∀ d, d * b = a → d = c : ZMod n → ZMod n → ZMod n → Prop) :=
  fun h => absurd (h 5) (by decide)

theorem left_involutory :
    ¬ ∀ (n : ℕ) [NeZero n], Partial.LeftInvolutory (fun a b c => c * b = a ∧ ∀ d, d * b = a → d = c : ZMod n → ZMod n → ZMod n → Prop) :=
  fun h => closed fun n _ => by
    have := h n
    exact fun a b => (this a b).imp fun _ k => k.1

theorem left_involutory_where_defined :
    ∀ (n : ℕ) [NeZero n], Partial.WhereDefined.LeftInvolutory (fun a b c => c * b = a ∧ ∀ d, d * b = a → d = c : ZMod n → ZMod n → ZMod n → Prop) :=
  fun n _ a b x v ⟨h, _⟩ ⟨_, k⟩ => (k b (by rw [mul_comm]; exact h)).symm

theorem torsion_free :
    ¬ ∀ (n : ℕ) [NeZero n], Partial.TorsionFree (fun a b c => c * b = a ∧ ∀ d, d * b = a → d = c : ZMod n → ZMod n → ZMod n → Prop) :=
  fun h => unital fun n _ => by
    have := h n
    exact Classical.not_not.mp fun u => Repeats.not_unital (well_defined n) u this

theorem diassociative :
    ¬ ∀ (n : ℕ) [NeZero n], Partial.Diassociative (fun a b c => c * b = a ∧ ∀ d, d * b = a → d = c : ZMod n → ZMod n → ZMod n → Prop) :=
  fun h => flexible fun n _ => by
    have := h n
    exact Classical.not_not.mp fun u => Repeats.not_flexible u this

theorem functionally_complete :
    ¬ ∀ (n : ℕ) [NeZero n], Partial.FunctionallyComplete (fun a b c => c * b = a ∧ ∀ d, d * b = a → d = c : ZMod n → ZMod n → ZMod n → Prop) :=
  fun h => Repeats.not_complete_of (S := ZMod 2) (z := 0) (b := 1) (fun v k => (k.2 0 (by simp)).symm) (by decide) (h 2)

theorem semisymmetric :
    ¬ ∀ (n : ℕ) [NeZero n], Partial.Semisymmetric (fun a b c => c * b = a ∧ ∀ d, d * b = a → d = c : ZMod n → ZMod n → ZMod n → Prop) :=
  fun h => closed fun n _ => by
    obtain h := h n
    exact Classical.byContradiction fun n => Partial.not_semisymmetric_of n h

theorem inverse_property :
    ¬ ∀ (n : ℕ) [NeZero n], Partial.InverseProperty (fun a b c => c * b = a ∧ ∀ d, d * b = a → d = c : ZMod n → ZMod n → ZMod n → Prop) :=
  fun h => closed fun n _ => by
    obtain h := h n
    exact Classical.byContradiction fun n => Partial.not_inverseProperty_of n h

theorem nilpotent :
    ¬ ∀ (n : ℕ) [NeZero n], Partial.Nilpotent (fun a b c => c * b = a ∧ ∀ d, d * b = a → d = c : ZMod n → ZMod n → ZMod n → Prop) :=
  fun h => closed fun n _ => by
    obtain h := h n
    exact Classical.byContradiction fun n => Partial.not_nilpotent_of n h

theorem solvable :
    ¬ ∀ (n : ℕ) [NeZero n], Partial.Solvable (fun a b c => c * b = a ∧ ∀ d, d * b = a → d = c : ZMod n → ZMod n → ZMod n → Prop) :=
  fun h => closed fun n _ => by
    obtain h := h n
    exact Classical.byContradiction fun n => Partial.not_solvable_of n h

theorem simple :
    ¬ ∀ (n : ℕ) [NeZero n], Partial.Simple (fun a b c => c * b = a ∧ ∀ d, d * b = a → d = c : ZMod n → ZMod n → ZMod n → Prop) :=
  fun h => closed fun n _ => by
    obtain h := h n
    exact Classical.byContradiction fun n => Partial.not_simple_of n h

theorem left_regular :
    ¬ ∀ (n : ℕ) [NeZero n], Partial.LeftRegular (fun a b c => c * b = a ∧ ∀ d, d * b = a → d = c : ZMod n → ZMod n → ZMod n → Prop) :=
  fun h => by
  exact LeftRegular.not_of (well_defined 5) (a := 2) (b := 1) (v := 2) (by decide) (by decide) (h 5)

theorem radicable :
    ¬ ∀ (n : ℕ) [NeZero n], Partial.Radicable (fun a b c => c * b = a ∧ ∀ d, d * b = a → d = c : ZMod n → ZMod n → ZMod n → Prop) :=
  fun h => Radicable.Parts.not_square (a := (0 : ZMod 2)) (by decide) (h 2)

theorem rigid :
    ¬ ∀ (n : ℕ) [NeZero n], Partial.Rigid (fun a b c => c * b = a ∧ ∀ d, d * b = a → d = c : ZMod n → ZMod n → ZMod n → Prop) :=
  fun h => Symmetries.not_rigid_part (· ^ 3) (by decide) (by decide) (a := (2 : ZMod 5)) (by decide) (h 5)

end binary.zmod.div
