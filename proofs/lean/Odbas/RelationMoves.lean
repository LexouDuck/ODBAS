import Mathlib.Algebra.Ring.Divisibility.Basic
import Mathlib.Algebra.Order.Group.Units
import Mathlib.Data.Fintype.Order
import Mathlib.Data.Setoid.Basic
import Mathlib.RingTheory.PrincipalIdealDomain
import Odbas.Moves
import Odbas.Reals
import Odbas.RealSymmetries
import Odbas.Divisors

/-! The symmetries of a relation: how the elements can be moved around, with the relation the same after that.
A relation is rigid when nothing can move. -/

namespace Odbas.RelationMoves
open Endorelation
variable {S : Type*} {R W : S → S → Prop}

/-- Some elements can move. -/
def Moving (R : S → S → Prop) : Prop := ∃ f g a, Symmetry R f g ∧ f a ≠ a

theorem Moving.not_rigid (h : Moving R) : ¬ Rigid R := fun r => h.elim fun f ⟨g, a, s, n⟩ => n (r f g s a)
/-- It is enough to have a movement that goes back when it is done twice. -/
theorem twice (f : S → S) (back : ∀ a, f (f a) = a) (h : ∀ a b, R a b → R (f a) (f b)) (a : S) (n : f a ≠ a) : Moving R :=
  ⟨f, f, a, ⟨back, back, fun a b => ⟨h a b, fun k => by have := h _ _ k; rwa [back, back] at this⟩⟩, n⟩
theorem pair (f g : S → S) (back : ∀ a, g (f a) = a) (forth : ∀ a, f (g a) = a) (h : ∀ a b, R a b ↔ R (f a) (f b)) (a : S) (n : f a ≠ a) : Moving R :=
  ⟨f, g, a, ⟨back, forth, h⟩, n⟩
theorem Moving.conv (h : Moving R) : Moving fun a b => R b a := h.elim fun f ⟨g, a, ⟨p, q, r⟩, n⟩ => ⟨f, g, a, ⟨p, q, fun _ _ => r _ _⟩, n⟩
theorem Moving.compl (h : Moving R) : Moving fun a b => ¬ R a b := h.elim fun f ⟨g, a, ⟨p, q, r⟩, n⟩ => ⟨f, g, a, ⟨p, q, fun _ _ => not_congr (r _ _)⟩, n⟩
/-- From ⊆ to ⊂, or from ≤ to <. -/
theorem Moving.proper (h : Moving R) (w : ∀ a b, W a b ↔ R a b ∧ ¬ R b a) : Moving W := h.elim fun f ⟨g, a, ⟨p, q, r⟩, n⟩ =>
  ⟨f, g, a, ⟨p, q, fun x y => by rw [w, w, r x y, r y x]⟩, n⟩
theorem Moving.weak (h : Moving R) (w : ∀ a b, W a b ↔ R a b ∨ a = b) : Moving W := h.elim fun f ⟨g, a, ⟨p, q, r⟩, n⟩ =>
  ⟨f, g, a, ⟨p, q, fun x y => by rw [w, w, r]; exact or_congr_right ⟨congrArg f, fun h => by rw [← p x, h, p]⟩⟩, n⟩
theorem conv (h : Rigid R) : Rigid fun a b => R b a := fun f g ⟨p, q, r⟩ => h f g ⟨p, q, fun _ _ => r _ _⟩

/-! ### Sets -/

open Symmetries in
theorem sets : Moving ((· ⊆ ·) : ZFSet.{0} → ZFSet.{0} → Prop) := twice elements elements_elements (fun _ _ h x hx =>
  mem_elements.mpr (h (mem_elements.mp hx))) _ elements_ne
theorem parts : Moving ((· ⊆ ·) : Set Bool → Set Bool → Prop) := twice (fun s => {x | (!x) ∈ s}) (fun s => by ext x; simp) (fun _ _ h _ hx => h hx)
  {true} fun e => by have := Set.ext_iff.mp e true; simp at this
theorem partitions : Moving ((· ≤ ·) : Setoid (Fin 3) → Setoid (Fin 3) → Prop) :=
  twice (Setoid.comap (Equiv.swap 0 1)) (fun r => by ext x y; simp [Setoid.comap_rel]) (fun _ _ h _ _ k => h k)
    (Setoid.ker ![0, 1, 0]) fun e => by
    have := (Setoid.ext_iff.mp e) 0 2
    revert this; simp [Setoid.comap_rel, Setoid.ker_def, Equiv.swap_apply_of_ne_of_ne]

/-! ### Divisors -/

theorem dvd_opposite {A : Type*} [Ring A] {a : A} (n : -a ≠ a) : Moving ((· ∣ ·) : A → A → Prop) :=
  twice (-·) neg_neg (fun _ _ h => neg_dvd.mpr (dvd_neg.mpr h)) a n
/-- The same where the multiplication is not associative. -/
theorem times_neg {A : Type*} [NonUnitalNonAssocRing A] {a : A} (n : -a ≠ a) : Moving fun a b : A => ∃ c, b = a * c :=
  twice (-·) neg_neg (fun _ _ ⟨c, h⟩ => ⟨c, by rw [h, neg_mul]⟩) a n
open Symmetries in
theorem nat_dvd : Moving ((· ∣ ·) : ℕ → ℕ → Prop) := twice swap swap_swap (fun _ _ => swap_dvd.mpr) 2 (by rw [swap_two]; decide)

/-! ### Orders -/

/-- Times 2, where that stays in the set. -/
theorem double {S : Type*} [LinearOrder S] (f g : S → S) (back : ∀ a, g (f a) = a) (forth : ∀ a, f (g a) = a) (h : ∀ a b, a < b → f a < f b)
    (k : ∀ a b, a < b → g a < g b) (a : S) (n : f a ≠ a) : Moving ((· < ·) : S → S → Prop) :=
  pair f g back forth (fun a b => ⟨h a b, fun l => by have := k _ _ l; rwa [back, back] at this⟩) a n
open Symmetries UnitInterval in
theorem unit : Moving ((· < ·) : {x : ℝ // 0 ≤ x ∧ x ≤ 1} → {x : ℝ // 0 ≤ x ∧ x ≤ 1} → Prop) :=
  pair sq rt rt_sq sq_rt (fun a b => by rw [← not_le, ← not_le]; exact not_congr sq_le.symm) half sq_ne
theorem closed : Moving ((· < ·) : {x : ℝ // -1 ≤ x ∧ x ≤ 1} → {x : ℝ // -1 ≤ x ∧ x ≤ 1} → Prop) := by
  have m := Reals.cube_strictMono
  have c := Reals.cbrt_strictMono
  have one : Reals.cbrt 1 = 1 := Reals.cbrt_eq (by norm_num)
  have neg : Reals.cbrt (-1) = -1 := Reals.cbrt_eq (by norm_num)
  refine pair (fun a => ⟨a.1 ^ 3, by have := m.monotone a.2.1; norm_num at this; exact this, by have := m.monotone a.2.2; norm_num at this; exact this⟩)
    (fun a => ⟨Reals.cbrt a.1, by have := c.monotone a.2.1; rwa [neg] at this, by have := c.monotone a.2.2; rwa [one] at this⟩)
    (fun a => Subtype.ext (Reals.cbrt_eq rfl)) (fun a => Subtype.ext (Reals.cube_cbrt _)) (fun a b => (m.lt_iff_lt (a := a.1) (b := b.1)).symm)
    ⟨1 / 2, by norm_num, by norm_num⟩ fun h => ?_
  have h := congrArg Subtype.val h; norm_num at h
theorem nonneg {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] : Moving ((· < ·) : {x : K // 0 ≤ x} → {x : K // 0 ≤ x} → Prop) :=
  double (fun a => ⟨2 * a.1, mul_nonneg zero_le_two a.2⟩) (fun a => ⟨a.1 / 2, div_nonneg a.2 zero_le_two⟩) (fun a => Subtype.ext (by simp))
    (fun a => Subtype.ext (mul_div_cancel₀ _ two_ne_zero)) (fun a b h => mul_lt_mul_of_pos_left (show a.1 < b.1 from h) two_pos)
    (fun a b h => div_lt_div_of_pos_right (show a.1 < b.1 from h) two_pos) ⟨1, zero_le_one⟩ fun h => by
      have h := congrArg Subtype.val h; norm_num at h
theorem units : Moving ((· < ·) : ℝˣ → ℝˣ → Prop) := by
  have t : ((Units.mk0 (2 : ℝ) two_ne_zero)⁻¹).1 = 2⁻¹ := rfl
  refine double (fun a => Units.mk0 2 two_ne_zero * a) (fun a => (Units.mk0 2 two_ne_zero)⁻¹ * a) (fun a => inv_mul_cancel_left _ _) (fun a => mul_inv_cancel_left _ _)
    (fun a b h => ?_) (fun a b h => ?_) 1 fun h => ?_
  · have h : a.1 < b.1 := h
    show 2 * a.1 < 2 * b.1; linarith
  · have h : a.1 < b.1 := h
    show (2 : ℝ)⁻¹ * a.1 < 2⁻¹ * b.1; linarith
  · have h := congrArg Units.val h; norm_num at h

section
variable {A : Type*} [AddCommGroup A] [Module ℝ A] [One A]
theorem step_double {c : ℝ} (c0 : 0 < c) {a b : A} (h : RealStep.lt a b) : RealStep.lt (c • a) (c • b) := by
  obtain ⟨r, p, rfl⟩ := h; exact ⟨c * r, mul_pos c0 p, by rw [smul_add, mul_smul]⟩
theorem step (one : (1 : A) ≠ 0) : Moving fun a b : {x : A // x ≠ 0} => RealStep.lt a.1 b.1 :=
  pair (fun a => ⟨(2 : ℝ) • a.1, smul_ne_zero two_ne_zero a.2⟩) (fun a => ⟨(2⁻¹ : ℝ) • a.1, smul_ne_zero (by norm_num) a.2⟩)
    (fun a => Subtype.ext (by show (2⁻¹ : ℝ) • (2 : ℝ) • a.1 = a.1; rw [smul_smul]; norm_num))
    (fun a => Subtype.ext (by show (2 : ℝ) • (2⁻¹ : ℝ) • a.1 = a.1; rw [smul_smul]; norm_num))
    (fun a b => ⟨step_double two_pos, fun h => by
      have := step_double (c := 2⁻¹) (by norm_num) h; rw [smul_smul, smul_smul] at this; norm_num at this; exact this⟩) ⟨1, one⟩ fun h => one (by
      have h : (2 : ℝ) • (1 : A) = 1 := congrArg Subtype.val h
      rw [two_smul] at h; exact left_eq_add.mp h.symm)
theorem step_units : Moving fun a b : ℂˣ => RealStep.lt a.1 b.1 := by
  obtain ⟨f, g, a, ⟨p, q, r⟩, n⟩ := step (A := ℂ) one_ne_zero
  let e : ℂˣ ≃ {x : ℂ // x ≠ 0} := unitsEquivNeZero
  exact ⟨fun a => e.symm (f (e a)), fun a => e.symm (g (e a)), e.symm a, ⟨fun a => by simp [p], fun a => by simp [q], fun a b => by
    have := r (e a) (e b)
    have l (x : {x : ℂ // x ≠ 0}) : (e.symm x).1 = x.1 := rfl
    show RealStep.lt a.1 b.1 ↔ RealStep.lt (e.symm (f (e a))).1 (e.symm (f (e b))).1
    rw [l, l]; exact this⟩, fun h => n (by simpa using h)⟩

/-! ### Steps that come together again -/

theorem chain (t : Endorelation.Transitive R) (h : ∀ a b c, R a b → R a c → b = c ∨ R b c ∨ R c b) : Confluent R := fun a b c p q => by
  have one {a b : S} (h : Relation.TransGen R a b) : R a b := by
    induction h with
    | single h => exact h
    | tail _ h ih => exact t _ _ _ ih h
  rcases p with rfl | p
  · exact ⟨c, q, .inl rfl⟩
  rcases q with rfl | q
  · exact ⟨b, .inl rfl, .inr p⟩
  rcases h a b c (one p) (one q) with rfl | k | k
  · exact ⟨b, .inl rfl, .inl rfl⟩
  · exact ⟨c, .inr (.single k), .inl rfl⟩
  · exact ⟨b, .inl rfl, .inr (.single k)⟩
theorem toward {z : S} (h : ∀ a, a = z ∨ R a z) : Confluent R := fun _ b c _ _ => ⟨z, (h b).imp id .single, (h c).imp id .single⟩
theorem stuck {a b c : S} (h : R a b) (k : R a c) (n : b ≠ c) (p : ∀ x, ¬ R b x) (q : ∀ x, ¬ R c x) : ¬ Confluent R := fun w => by
  have stay {b d : S} (p : ∀ x, ¬ R b x) (h : Leads R b d) : d = b := by
    rcases h with rfl | h
    · rfl
    · obtain ⟨x, l, _⟩ := Relation.TransGen.head'_iff.mp h; exact absurd l (p x)
  obtain ⟨d, l, m⟩ := w a b c (.inr (.single h)) (.inr (.single k))
  exact n ((stay p l).symm.trans (stay q m))

theorem lt_line {a b c : A} (h : RealStep.lt a b) (k : RealStep.lt a c) : b = c ∨ RealStep.lt b c ∨ RealStep.lt c b := by
  obtain ⟨r, _, rfl⟩ := h; obtain ⟨s, _, rfl⟩ := k
  rcases lt_trichotomy r s with l | rfl | l
  · exact .inr (.inl ⟨s - r, sub_pos.mpr l, by rw [add_assoc, ← add_smul, add_sub_cancel]⟩)
  · exact .inl rfl
  · exact .inr (.inr ⟨r - s, sub_pos.mpr l, by rw [add_assoc, ← add_smul, add_sub_cancel]⟩)
theorem gt_line {a b c : A} (h : RealStep.lt b a) (k : RealStep.lt c a) : b = c ∨ RealStep.lt b c ∨ RealStep.lt c b := by
  obtain ⟨r, _, rfl⟩ := h; obtain ⟨s, _, e⟩ := k
  have e : c = b + (r - s) • 1 := by rw [sub_smul, ← add_sub_assoc, ← e, add_sub_cancel_right]
  rcases lt_trichotomy r s with l | rfl | l
  · exact .inr (.inr ⟨s - r, sub_pos.mpr l, by rw [e, add_assoc, ← add_smul]; simp⟩)
  · exact .inl (by rw [e]; simp)
  · exact .inr (.inl ⟨r - s, sub_pos.mpr l, e.symm⟩)
variable (one : (1 : A) ≠ 0) {T : Type*} (v : T → A) (i : Function.Injective v)
include one i
theorem confluent_lt : Confluent fun a b : T => RealStep.lt (v a) (v b) := chain (fun _ _ _ => (RealStep.strict one).trans) fun _ _ _ h k =>
  (lt_line h k).imp (i ·) id
theorem confluent_gt : Confluent fun a b : T => RealStep.lt (v b) (v a) := chain (fun _ _ _ h k => (RealStep.strict one).trans k h) fun _ _ _ h k =>
  (gt_line h k).imp (i ·) Or.symm
theorem confluent_le : Confluent fun a b : T => RealStep.le (v a) (v b) := by
  have w (a b : T) : RealStep.le (v a) (v b) ↔ RealStep.lt (v a) (v b) ∨ a = b := by rw [RealStep.le_iff, i.eq_iff]
  refine chain (fun a b c h k => ?_) fun a b c h k => ?_
  · simp only [w] at *
    rcases h with h | rfl
    · rcases k with k | rfl
      · exact .inl ((RealStep.strict one).trans h k)
      · exact .inl h
    · exact k
  · simp only [w] at *
    rcases h with h | rfl
    · rcases k with k | rfl
      · exact (lt_line h k).elim (fun e => .inl (i e)) (.inr ∘ Or.imp .inl .inl)
      · exact .inr (.inr (.inl h))
    · exact .inr (.inl k)
theorem confluent_ge : Confluent fun a b : T => RealStep.le (v b) (v a) := by
  have w (a b : T) : RealStep.le (v a) (v b) ↔ RealStep.lt (v a) (v b) ∨ a = b := by rw [RealStep.le_iff, i.eq_iff]
  refine chain (fun a b c h k => ?_) fun a b c h k => ?_
  · simp only [w] at *
    rcases h with h | rfl
    · rcases k with k | rfl
      · exact .inl ((RealStep.strict one).trans k h)
      · exact .inl h
    · exact k
  · simp only [w] at *
    rcases h with h | rfl
    · rcases k with k | rfl
      · exact (gt_line h k).elim (fun e => .inl (i e)) (fun l => .inr (l.symm.imp .inl .inl))
      · exact .inr (.inr (.inl h))
    · exact .inr (.inl k)
end

/-! ### Relations that end -/

/-- On a finite set, an order always ends. -/
theorem ends [Finite S] (t : Endorelation.Transitive R) (i : AntiReflexive R) : ConverselyWellFounded R := fun Z ⟨x, h⟩ => by
  haveI : IsTrans S fun a b => R b a := ⟨fun _ _ _ h k => t _ _ _ k h⟩
  haveI : Std.Irrefl fun a b => R b a := ⟨i⟩
  obtain ⟨m, k, l⟩ := (Finite.wellFounded_of_trans_of_irrefl fun a b => R b a).has_min {a | Z a} ⟨x, h⟩
  exact ⟨m, k, fun n => l n⟩
/-- After one step, there is nothing. -/
theorem one_step (h : ∀ a b c, R a b → ¬ R b c) : ConverselyWellFounded R := fun Z ⟨x, k⟩ => by
  by_cases l : ∃ y, Z y ∧ R x y
  · obtain ⟨y, m, n⟩ := l; exact ⟨y, m, fun c _ => h x y c n⟩
  · exact ⟨x, k, fun n m o => l ⟨n, m, o⟩⟩

/-! ### Joins and meets -/

section
variable {A : Type*} [CommRing A] [IsPrincipalIdealRing A]
theorem joins : HasJoins ((· ∣ ·) : A → A → Prop) := fun a b => by
  obtain ⟨u, h⟩ := (IsPrincipalIdealRing.principal (Ideal.span {a} ⊓ Ideal.span {b})).principal
  have k (v : A) : (a ∣ v ∧ b ∣ v) ↔ u ∣ v := by
    rw [← Ideal.mem_span_singleton, ← Ideal.mem_span_singleton (x := v) (y := b), ← Ideal.mem_span_singleton (x := v) (y := u), ← Ideal.mem_inf, h]
  exact ⟨u, ((k u).mpr dvd_rfl).1, ((k u).mpr dvd_rfl).2, fun v p q => (k v).mp ⟨p, q⟩⟩
theorem meets : HasMeets ((· ∣ ·) : A → A → Prop) := fun a b => by
  obtain ⟨u, h⟩ := (IsPrincipalIdealRing.principal (Ideal.span {a} ⊔ Ideal.span {b})).principal
  have h : Ideal.span {a} ⊔ Ideal.span {b} = Ideal.span {u} := h
  refine ⟨u, ?_, ?_, fun v p q => ?_⟩
  · exact Ideal.span_singleton_le_span_singleton.mp (h ▸ le_sup_left)
  · exact Ideal.span_singleton_le_span_singleton.mp (h ▸ le_sup_right)
  · refine Ideal.span_singleton_le_span_singleton.mp (h ▸ ?_)
    exact sup_le (Ideal.span_singleton_le_span_singleton.mpr p) (Ideal.span_singleton_le_span_singleton.mpr q)
end
instance {n : ℕ} : IsPrincipalIdealRing (ZMod n) := IsPrincipalIdealRing.of_surjective (Int.castRingHom (ZMod n)) ZMod.intCast_surjective

end Odbas.RelationMoves
