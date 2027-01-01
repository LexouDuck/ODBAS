import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Odbas.NearMisses

/-! The means, where they are not defined everywhere: the arithmetic one for whole numbers, as 1/2 is not
one of them, and the harmonic one for numbers of any sign, as a and −a have none. -/

namespace Odbas.PartialAverages
set_option linter.unusedSectionVars false
open Partial

section
variable {S : Type*} {op : S → S → S → Prop}

theorem flexible (c : Commutative op) : Flexible op := fun a b v => by simp only [c a b, c a]
/-- When a ○ a is a, wherever it is defined, so are all the powers of a. -/
theorem powerAssociative {out : Option S} (i : ∀ a, some a ≠ out → op a a a)
    (n : ∀ a v, some a = out → ¬ op a a v) (w : WellDefined op) : PowerAssociative op := fun a m k v => by
  by_cases h : some a = out
  · have none : ∀ n x, ¬ Power op a (n + 1) x := fun n => by
      induction n with
      | zero => rintro x ⟨y, rfl, h'⟩; exact n _ _ h h'
      | succ n ih => rintro x ⟨y, h', _⟩; exact ih y h'
    constructor
    · rintro ⟨x, y, hx, hy, hv⟩
      cases m with
      | succ m => exact absurd hx (none m x)
      | zero =>
        cases k with
        | succ k => exact absurd hy (none k y)
        | zero => obtain rfl : x = a := hx; obtain rfl : y = x := hy; exact absurd hv (n _ _ h)
    · exact fun k => absurd k (none _ _)
  · have all : ∀ n x, Power op a n x ↔ x = a := fun n => by
      induction n with
      | zero => exact fun x => Iff.rfl
      | succ n ih =>
        refine fun x => ⟨?_, ?_⟩
        · rintro ⟨y, h', k⟩
          obtain rfl := (ih y).mp h'; exact w _ _ _ _ _ _ rfl rfl k (i _ h)
        · rintro rfl; exact ⟨x, (ih x).mpr rfl, i x h⟩
    constructor
    · rintro ⟨x, y, hx, hy, hv⟩
      obtain rfl := (all _ _).mp hx; obtain rfl := (all _ _).mp hy
      exact (all _ _).mpr (w _ _ _ _ _ _ rfl rfl hv (i _ h))
    · intro hv
      obtain rfl := (all _ _).mp hv
      exact ⟨v, v, (all _ _).mpr rfl, (all _ _).mpr rfl, i _ h⟩
end

/-! ### The arithmetic mean of whole numbers -/

/-- `op a b c` says that c is halfway between a and b. -/
structure Halfway {S : Type*} (op : S → S → S → Prop) (v : S → ℤ) (n : ℕ → S) : Prop where
  injective : ∀ {a b}, v a = v b → a = b
  same : ∀ a b c, op a b c ↔ v a + v b = 2 * v c
  whole : ∀ k, v (n k) = k

namespace Halfway
variable {S : Type*} {op : S → S → S → Prop} {v : S → ℤ} {n : ℕ → S} (h : Halfway op v n)
include h

/-- To decide it on numbers. -/
theorem at_numbers (i j k : ℕ) : op (n i) (n j) (n k) ↔ i + j = 2 * k := by
  rw [h.same, h.whole, h.whole, h.whole]; omega
theorem ne {i j : ℕ} (k : i ≠ j) : n i ≠ n j := fun e => k (by
  have := congrArg v e; rw [h.whole, h.whole] at this; exact_mod_cast this)
/-- 0 and 1 have nothing halfway. -/
theorem odd (c : S) : ¬ op (n 0) (n 1) c := fun k => by
  rw [h.same, h.whole, h.whole] at k; push_cast at k; omega
theorem odd' (c : S) : ¬ op (n 1) (n 0) c := fun k => by
  rw [h.same, h.whole, h.whole] at k; push_cast at k; omega

theorem wellDefined : WellDefined op := by
  rintro a b c d x y rfl rfl k l; rw [h.same] at k l; exact h.injective (by omega)
theorem commutative : Commutative op := fun a b v => by rw [h.same, h.same, add_comm]
theorem flexible : Flexible op := PartialAverages.flexible h.commutative
theorem idempotent : Idempotent op := fun a => by rw [h.same]; omega
theorem self {a v : S} : op a a v ↔ v = a :=
  ⟨fun k => h.wellDefined _ _ _ _ _ _ rfl rfl k (h.idempotent a), fun k => k ▸ h.idempotent v⟩
theorem leftCancellative : LeftCancellative op := fun a b c x k l => by
  rw [h.same] at k l; exact h.injective (by omega)
theorem rightCancellative : RightCancellative op := fun a b c x k l => by
  rw [h.same] at k l; exact h.injective (by omega)
theorem jordanIdentity : JordanIdentity op := fun a b v => by
  constructor
  · rintro ⟨x, y, k, l, m⟩
    obtain rfl := h.self.mp l
    exact ⟨y, x, l, (h.commutative _ _ _).mp k, (h.commutative _ _ _).mp m⟩
  · rintro ⟨x, y, k, l, m⟩
    obtain rfl := h.self.mp k
    exact ⟨y, x, (h.commutative _ _ _).mp l, k, (h.commutative _ _ _).mp m⟩
theorem powerAssociative : PowerAssociative op := PartialAverages.powerAssociative (out := none)
  (fun a _ => h.idempotent a) (fun _ _ k => by cases k) h.wellDefined
theorem regular : Regular op := fun a => ⟨a, a, h.idempotent a, h.idempotent a⟩
theorem uniquelyRegular : UniquelyRegular op := fun a =>
  ⟨a, ⟨⟨a, h.idempotent a, h.idempotent a⟩, a, h.idempotent a, h.idempotent a⟩, fun x ⟨⟨y, k, l⟩, _⟩ => by
    rw [h.same] at k l; exact h.injective (by omega)⟩

theorem not_closed : ¬ Closed op := fun k => by obtain ⟨c, k⟩ := k (n 0) (n 1); exact h.odd c k
/-- A neutral element would have to be 0, and also 2. -/
theorem no_side {e : S} (k : (∀ a, op e a a) ∨ ∀ a, op a e a) : False := by
  have k : ∀ a, op a e a := k.elim (fun k a => (h.commutative _ _ _).mp (k a)) id
  have k0 := k (n 0)
  have k2 := k (n 2)
  rw [h.same, h.whole] at k0 k2; push_cast at k0 k2; omega
theorem no_neutral (e : S) : ¬ Neutral op e := fun k => h.no_side (.inr fun a => (k a).1)
theorem not_leftUnital : ¬ LeftUnital op := fun ⟨_, k, _⟩ => h.no_side (.inl k)
theorem not_rightUnital : ¬ RightUnital op := fun ⟨_, k, _⟩ => h.no_side (.inr k)
theorem not_weaklyInversible : ¬ WeaklyInversible op := fun ⟨_, k, _⟩ => h.no_side k
theorem not_leftAbsorbant : ¬ LeftAbsorbant op := fun ⟨z, k⟩ => by
  have k0 := k (n 0)
  have k2 := k (n 2)
  rw [h.same, h.whole] at k0 k2; push_cast at k0 k2; omega
theorem not_rightAbsorbant : ¬ RightAbsorbant op := fun ⟨z, k⟩ =>
  h.not_leftAbsorbant ⟨z, fun a => (h.commutative _ _ _).mp (k a)⟩
theorem not_absorbant : ¬ Absorbant op := fun ⟨z, k⟩ => h.not_leftAbsorbant ⟨z, fun a => (k a).2⟩
theorem not_unipotent : ¬ Unipotent op := fun k =>
  h.ne (i := 0) (j := 1) (by decide) (h.self.mp ((k (n 0) (n 1) (n 0)).mp (h.idempotent _)))
/-- 0 and 2 have 1 halfway, and nothing halfway between 1 and 0. -/
theorem not_leftZeropotent : ¬ LeftZeropotent op := fun k => by
  obtain ⟨x, k, l⟩ := (k (n 0) (n 1) (n 0)).mpr (h.idempotent _)
  obtain rfl := h.self.mp k; exact h.odd' _ l
theorem not_rightZeropotent : ¬ RightZeropotent op := fun k => by
  obtain ⟨x, k, l⟩ := (k (n 0) (n 1) (n 0)).mpr (h.idempotent _)
  obtain rfl := h.self.mp k; exact h.odd _ l
theorem not_leftUnar : ¬ LeftUnar op := fun k => h.odd _ ((k (n 0) (n 0) (n 1) (n 0)).mp (h.idempotent _))
theorem not_rightUnar : ¬ RightUnar op := fun k => h.odd' _ ((k (n 0) (n 0) (n 1) (n 0)).mp (h.idempotent _))
theorem not_leftZero : ¬ LeftZero op := fun k => h.odd _ (k (n 0) (n 1))
theorem not_rightZero : ¬ RightZero op := fun k => h.odd _ (k (n 0) (n 1))
theorem not_conservative : ¬ Conservative op := fun k => (k (n 0) (n 1)).elim (h.odd _) (h.odd _)
theorem not_central : ¬ Central op := fun k => by
  obtain ⟨x, _, k, _⟩ := k (n 0) (n 1) (n 0); exact h.odd _ k
theorem not_leftAlternative : ¬ LeftAlternative op := fun k => by
  -- (0 ○ 0) ○ 2 is 1, and 0 ○ (0 ○ 2) is 0 ○ 1
  obtain ⟨x, k, l⟩ := (k (n 0) (n 2) (n 1)).mp ⟨n 0, h.idempotent _, (h.at_numbers 0 2 1).mpr rfl⟩
  obtain rfl := h.wellDefined _ _ _ _ _ _ rfl rfl k ((h.at_numbers 0 2 1).mpr rfl)
  exact h.odd _ l
theorem not_rightAlternative : ¬ RightAlternative op := fun k => by
  obtain ⟨x, k, l⟩ := (k (n 0) (n 2) (n 1)).mpr ⟨n 0, h.idempotent _, (h.at_numbers 2 0 1).mpr rfl⟩
  obtain rfl := h.wellDefined _ _ _ _ _ _ rfl rfl k ((h.at_numbers 2 0 1).mpr rfl)
  exact h.odd' _ l
theorem not_associative : ¬ Associative op := fun k => h.not_leftAlternative fun a b v => k a a b v
/-- (0 ○ 2) ○ (0 ○ 6) would be 1 ○ 3, but 2 ○ 6 is 4, and (0 ○ 4) is 2. Here with 1 and 3: 1 ○ 3 is 2, and
0 ○ 2 is 1, but 0 ○ 1 is nothing. -/
theorem not_leftAutodistributive : ¬ LeftAutodistributive op := fun k => by
  obtain ⟨x, _, k, _⟩ := (k (n 0) (n 1) (n 3) (n 1)).mp
    ⟨n 2, (h.at_numbers 1 3 2).mpr rfl, (h.at_numbers 0 2 1).mpr rfl⟩
  exact h.odd _ k
theorem not_rightAutodistributive : ¬ RightAutodistributive op := fun k => by
  obtain ⟨x, _, k, _⟩ := (k (n 0) (n 1) (n 3) (n 1)).mp
    ⟨n 2, (h.at_numbers 1 3 2).mpr rfl, (h.at_numbers 2 0 1).mpr rfl⟩
  exact h.odd' _ k
theorem not_leftSemimedial : ¬ LeftSemimedial op := fun k => by
  obtain ⟨x, _, k, _⟩ := (k (n 0) (n 1) (n 3) (n 1)).mp
    ⟨n 0, n 2, h.idempotent _, (h.at_numbers 1 3 2).mpr rfl, (h.at_numbers 0 2 1).mpr rfl⟩
  exact h.odd _ k
theorem not_rightSemimedial : ¬ RightSemimedial op := fun k => by
  obtain ⟨x, _, k, _⟩ := (k (n 0) (n 1) (n 3) (n 1)).mp
    ⟨n 2, n 0, (h.at_numbers 1 3 2).mpr rfl, h.idempotent _, (h.at_numbers 2 0 1).mpr rfl⟩
  exact h.odd' _ k
theorem not_medial : ¬ Medial op := fun k => h.not_leftSemimedial fun a b c v => k a a b c v
/-- 1 ○ (1 ○ (1 ○ 5)) is 1 ○ 2, and ((1 ○ 1) ○ 1) ○ 5 is 3. -/
theorem not_moufang : ¬ Moufang op := fun k => by
  obtain ⟨x, y, k, l, m⟩ := (k (n 1) (n 1) (n 5) (n 3)).mpr
    ⟨n 1, n 1, h.idempotent _, h.idempotent _, (h.at_numbers 1 5 3).mpr rfl⟩
  rw [h.same, h.whole, h.whole] at k m; rw [h.same, h.whole] at l; push_cast at k l m; omega

theorem leftDivisible (s : ∀ x, ∃ a, v a = x) : LeftDivisible op := fun a b => by
  obtain ⟨x, k⟩ := s (2 * v b - v a)
  exact ⟨x, (h.same _ _ _).mpr (by rw [k]; ring), fun y l => h.injective (by
    have := (h.same _ _ _).mp l; omega)⟩
theorem rightDivisible (s : ∀ x, ∃ a, v a = x) : RightDivisible op := fun a b => by
  obtain ⟨x, k, u⟩ := h.leftDivisible s a b
  exact ⟨x, (h.commutative _ _ _).mp k, fun y l => u y ((h.commutative _ _ _).mp l)⟩
theorem not_leftDivisible (p : ∀ a, 0 ≤ v a) : ¬ LeftDivisible op := fun k => by
  obtain ⟨x, k, _⟩ := k (n 1) (n 0)
  rw [h.same, h.whole, h.whole] at k; have := p x; push_cast at k; omega
theorem not_rightDivisible (p : ∀ a, 0 ≤ v a) : ¬ RightDivisible op := fun k => by
  obtain ⟨x, k, _⟩ := k (n 1) (n 0)
  rw [h.same, h.whole, h.whole] at k; have := p x; push_cast at k; omega
end Halfway

/-! ### The harmonic mean of numbers of any sign -/

/-- `2ab / (a + b)` is defined, and is `c`. -/
abbrev harmonic {K : Type*} [Field K] (a b c : K) : Prop := a + b ≠ 0 ∧ 2 * a * b / (a + b) = c

section
variable {K : Type*} [Field K] [CharZero K]
private theorem two_ne : (2 : K) ≠ 0 := by norm_num
local notation "H" => (harmonic : K → K → K → Prop)

omit [CharZero K] in
theorem harmonic_iff (a b c : K) : harmonic a b c ↔ a + b ≠ 0 ∧ 2 * a * b = c * (a + b) := by
  constructor <;> rintro ⟨h, k⟩ <;> refine ⟨h, ?_⟩
  · rw [← k, div_mul_cancel₀ _ h]
  · rw [k, mul_div_cancel_right₀ _ h]
theorem harmonic_self {a : K} (h : a ≠ 0) : harmonic a a a :=
  ⟨by rw [← two_mul]; exact mul_ne_zero two_ne h, by field_simp; ring⟩
/-- 0 has no mean with itself. -/
theorem harmonic_zero (c : K) : ¬ harmonic 0 0 c := fun h => h.1 (add_zero 0)
theorem harmonic_opposite (a c : K) : ¬ harmonic a (-a) c := fun h => h.1 (add_neg_cancel a)
/-- 0 and anything else have 0. -/
theorem harmonic_from_zero {a : K} (h : a ≠ 0) : harmonic 0 a 0 := ⟨by rwa [zero_add], by simp⟩

theorem harmonic_wellDefined : WellDefined H := by
  rintro a b c d x y rfl rfl ⟨_, k⟩ ⟨_, l⟩; exact k.symm.trans l
theorem harmonic_commutative : Commutative H := fun a b v => by
  rw [harmonic, harmonic, add_comm, mul_right_comm]
theorem harmonic_flexible : Flexible H := flexible harmonic_commutative
theorem harmonic_idempotent_where_defined : WhereDefined.Idempotent H := fun a v h => by
  have : a ≠ 0 := fun e => harmonic_zero v (e ▸ h)
  exact harmonic_wellDefined _ _ _ _ _ _ rfl rfl h (harmonic_self this)
theorem harmonic_jordanIdentity : JordanIdentity H := fun a b v => by
  constructor
  · rintro ⟨x, y, k, l, m⟩
    obtain rfl := harmonic_idempotent_where_defined _ _ l
    exact ⟨y, x, l, (harmonic_commutative _ _ _).mp k, (harmonic_commutative _ _ _).mp m⟩
  · rintro ⟨x, y, k, l, m⟩
    obtain rfl := harmonic_idempotent_where_defined _ _ k
    exact ⟨y, x, (harmonic_commutative _ _ _).mp l, k, (harmonic_commutative _ _ _).mp m⟩
theorem harmonic_powerAssociative : PowerAssociative H := powerAssociative (out := some 0)
  (fun _ h => harmonic_self fun e => h (congrArg some e))
  (fun _ v h => Option.some.inj h ▸ harmonic_zero v) harmonic_wellDefined
theorem harmonic_absorbant_where_defined : WhereDefined.Absorbant H :=
  ⟨0, ⟨1, 0, .inr (harmonic_from_zero one_ne_zero)⟩, fun a v h => by
    rcases h with ⟨_, h⟩ | ⟨_, h⟩ <;> rw [← h] <;> simp⟩
theorem harmonic_leftAbsorbant_where_defined : WhereDefined.LeftAbsorbant H :=
  ⟨0, ⟨1, 0, harmonic_from_zero one_ne_zero⟩, fun a v h => by rw [← h.2]; simp⟩
theorem harmonic_rightAbsorbant_where_defined : WhereDefined.RightAbsorbant H :=
  ⟨0, ⟨1, 0, (harmonic_commutative _ _ _).mp (harmonic_from_zero one_ne_zero)⟩, fun a v h => by
    rw [← h.2]; simp⟩
theorem harmonic_leftCancellative_except : Except.LeftCancellative H 0 := fun a b c x h _ _ k l => by
  rw [harmonic_iff] at k l
  obtain ⟨k0, k⟩ := k
  obtain ⟨l0, l⟩ := l
  refine mul_left_cancel₀ (mul_ne_zero two_ne (mul_ne_zero h h)) ?_
  linear_combination (a + c) * k - (a + b) * l
theorem harmonic_rightCancellative_except : Except.RightCancellative H 0 := fun a b c x h hb hc k l =>
  harmonic_leftCancellative_except a b c x h hb hc ((harmonic_commutative _ _ _).mp k)
    ((harmonic_commutative _ _ _).mp l)
theorem harmonic_regular_except : Except.Regular H 0 := fun a h =>
  ⟨a, a, harmonic_self h, harmonic_self h⟩
theorem harmonic_uniquelyRegular_except : Except.UniquelyRegular H 0 := fun a h =>
  ⟨a, ⟨⟨a, harmonic_self h, harmonic_self h⟩, a, harmonic_self h, harmonic_self h⟩,
    fun x ⟨⟨y, k, l⟩, _⟩ => by
    have cancel : ∀ {b}, harmonic a b a → b = a := fun {b} k => by
      have k := ((harmonic_iff _ _ _).mp k).2
      exact mul_left_cancel₀ h (by linear_combination k)
    obtain rfl := cancel ((harmonic_commutative _ _ _).mp l)
    exact cancel k⟩

theorem not_harmonic_closed : ¬ Closed H := fun h => by obtain ⟨c, h⟩ := h 0 0; exact harmonic_zero c h
theorem no_harmonic_neutral (e : K) : ¬ Neutral H e := fun h => by
  by_cases k : e = 0
  · subst k; exact harmonic_zero _ (h 0).1
  · exact harmonic_opposite e _ (h (-e)).2
theorem not_harmonic_leftUnital : ¬ LeftUnital H := fun ⟨e, h, _⟩ => by
  by_cases k : e = 0
  · subst k; exact harmonic_zero _ (h 0)
  · exact harmonic_opposite e _ (h (-e))
theorem not_harmonic_rightUnital : ¬ RightUnital H := fun ⟨e, h, _⟩ => by
  by_cases k : e = 0
  · subst k; exact harmonic_zero _ (h 0)
  · exact harmonic_opposite e _ ((harmonic_commutative _ _ _).mp (h (-e)))
theorem not_harmonic_weaklyInversible : ¬ WeaklyInversible H := fun ⟨e, h, _⟩ => by
  have h : ∀ a, harmonic e a a := h.elim id fun h a => (harmonic_commutative _ _ _).mp (h a)
  by_cases k : e = 0
  · subst k; exact harmonic_zero _ (h 0)
  · exact harmonic_opposite e _ (h (-e))
theorem not_harmonic_leftAbsorbant : ¬ LeftAbsorbant H := fun ⟨z, h⟩ => harmonic_opposite z _ (h (-z))
theorem not_harmonic_rightAbsorbant : ¬ RightAbsorbant H := fun ⟨z, h⟩ =>
  harmonic_opposite z _ ((harmonic_commutative _ _ _).mp (h (-z)))
theorem not_harmonic_absorbant : ¬ Absorbant H := fun ⟨z, h⟩ => harmonic_opposite z _ (h (-z)).2
theorem not_harmonic_idempotent : ¬ Idempotent H := fun h => harmonic_zero _ (h 0)
theorem not_harmonic_regular : ¬ Regular H := fun h => by
  obtain ⟨x, y, ⟨_, k⟩, l⟩ := h 0
  rw [mul_zero, zero_mul, zero_div] at k; rw [← k] at l; exact harmonic_zero _ l
theorem not_harmonic_uniquelyRegular : ¬ UniquelyRegular H := fun h => by
  obtain ⟨x, ⟨⟨y, ⟨_, k⟩, l⟩, _⟩, _⟩ := h 0
  rw [mul_zero, zero_mul, zero_div] at k; rw [← k] at l; exact harmonic_zero _ l
theorem not_harmonic_leftCancellative : ¬ LeftCancellative H := fun h => absurd
  (h 0 1 2 0 (harmonic_from_zero one_ne_zero) (harmonic_from_zero two_ne)) (by norm_num)
theorem not_harmonic_rightCancellative : ¬ RightCancellative H := fun h => absurd
  (h 0 1 2 0 ((harmonic_commutative _ _ _).mp (harmonic_from_zero one_ne_zero))
    ((harmonic_commutative _ _ _).mp (harmonic_from_zero two_ne))) (by norm_num)
/-- (0 ○ 1) ○ 1 is 0, and 0 ○ (1 ○ 1) too. But (1 ○ 0) ○ 0 is nothing, and 0 ○ 0 neither: so with 1, 1
and 2, for which the results are 4/3 and 8/7. -/
theorem not_harmonic_leftAlternative : ¬ LeftAlternative H := fun h => by
  obtain ⟨x, ⟨_, k⟩, _, l⟩ := (h 1 2 (4 / 3)).mp
    ⟨1, harmonic_self one_ne_zero, by norm_num, by norm_num⟩
  norm_num at k; rw [← k] at l; norm_num at l
theorem not_harmonic_rightAlternative : ¬ RightAlternative H := fun h => by
  obtain ⟨x, ⟨_, k⟩, _, l⟩ := (h 1 2 (4 / 3)).mpr
    ⟨1, harmonic_self one_ne_zero, by norm_num, by norm_num⟩
  norm_num at k; rw [← k] at l; norm_num at l
theorem not_harmonic_associative : ¬ Associative H := fun h =>
  not_harmonic_leftAlternative fun a b v => h a a b v
theorem not_harmonic_moufang : ¬ Moufang H := fun h => by
  obtain ⟨x, y, ⟨_, k⟩, ⟨_, l⟩, _, m⟩ := (h 1 1 2 (4 / 3)).mpr
    ⟨1, 1, harmonic_self one_ne_zero, harmonic_self one_ne_zero, by norm_num, by norm_num⟩
  norm_num at k; rw [← k] at l; norm_num at l; rw [← l] at m; norm_num at m
theorem not_harmonic_unipotent : ¬ Unipotent H := fun h =>
  harmonic_zero _ ((h 1 0 1).mp (harmonic_self one_ne_zero))
theorem not_harmonic_leftZeropotent : ¬ LeftZeropotent H := fun h => by
  obtain ⟨x, k, l⟩ := (h 1 (-1) 1).mpr (harmonic_self one_ne_zero)
  obtain rfl := harmonic_idempotent_where_defined _ _ k
  exact l.1 (neg_add_cancel 1)
theorem not_harmonic_rightZeropotent : ¬ RightZeropotent H := fun h => by
  obtain ⟨x, k, l⟩ := (h 1 (-1) 1).mpr (harmonic_self one_ne_zero)
  obtain rfl := harmonic_idempotent_where_defined _ _ k
  exact l.1 (add_neg_cancel 1)
theorem not_harmonic_leftUnar : ¬ LeftUnar H := fun h =>
  harmonic_zero _ ((h 0 1 0 0).mp (harmonic_from_zero one_ne_zero))
theorem not_harmonic_rightUnar : ¬ RightUnar H := fun h =>
  harmonic_zero _ ((h 0 1 0 0).mp ((harmonic_commutative _ _ _).mp (harmonic_from_zero one_ne_zero)))
theorem not_harmonic_leftZero : ¬ LeftZero H := fun h => harmonic_zero _ (h 0 0)
theorem not_harmonic_rightZero : ¬ RightZero H := fun h => harmonic_zero _ (h 0 0)
theorem not_harmonic_conservative : ¬ Conservative H := fun h =>
  (h 0 0).elim (harmonic_zero _) (harmonic_zero _)
theorem not_harmonic_central : ¬ Central H := fun h => by
  obtain ⟨x, _, k, _⟩ := h 0 0 0; exact harmonic_zero _ k
/-- 0 ○ (1 ○ 1) is 0, but (0 ○ 1) ○ (0 ○ 1) is 0 ○ 0. -/
theorem not_harmonic_leftAutodistributive : ¬ LeftAutodistributive H := fun h => by
  obtain ⟨x, y, ⟨_, k⟩, ⟨_, l⟩, m⟩ := (h 0 1 1 0).mp
    ⟨1, harmonic_self one_ne_zero, harmonic_from_zero one_ne_zero⟩
  norm_num at k l; subst k l; exact harmonic_zero _ m
theorem not_harmonic_rightAutodistributive : ¬ RightAutodistributive H := fun h => by
  obtain ⟨x, y, ⟨_, k⟩, ⟨_, l⟩, m⟩ := (h 0 1 1 0).mp
    ⟨1, harmonic_self one_ne_zero, (harmonic_commutative _ _ _).mp (harmonic_from_zero one_ne_zero)⟩
  norm_num at k l; subst k l; exact harmonic_zero _ m
/-- (1 ○ 1) ○ (0 ○ −1) is 1 ○ 0, but 1 ○ −1 is nothing. -/
theorem not_harmonic_leftSemimedial : ¬ LeftSemimedial H := fun h => by
  obtain ⟨x, y, _, l, _⟩ := (h 1 0 (-1) 0).mp ⟨1, 0, harmonic_self one_ne_zero,
    harmonic_from_zero (neg_ne_zero.mpr one_ne_zero), by norm_num, by norm_num⟩
  exact harmonic_opposite 1 _ l
theorem not_harmonic_rightSemimedial : ¬ RightSemimedial H := fun h => by
  obtain ⟨x, y, _, l, _⟩ := (h 1 0 (-1) 0).mp ⟨0, 1, harmonic_from_zero (neg_ne_zero.mpr one_ne_zero),
    harmonic_self one_ne_zero, by norm_num, by norm_num⟩
  exact l.1 (neg_add_cancel 1)
theorem not_harmonic_medial : ¬ Medial H := fun h =>
  not_harmonic_leftSemimedial fun a b c v => h a a b c v
/-- The mean of 1 and x is 2 for no x: it would be 2x = 2(1 + x). -/
theorem not_harmonic_leftDivisible : ¬ LeftDivisible H := fun h => by
  obtain ⟨x, k, _⟩ := h 1 2
  have k := ((harmonic_iff _ _ _).mp k).2
  exact two_ne (by linear_combination -k)
theorem not_harmonic_rightDivisible : ¬ RightDivisible H := fun h => by
  obtain ⟨x, k, _⟩ := h 1 2
  have k := ((harmonic_iff _ _ _).mp k).2
  exact two_ne (by linear_combination -k)
end
end Odbas.PartialAverages
