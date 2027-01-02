import Mathlib.Algebra.Order.Ring.Rat
import Mathlib.Order.ConditionallyCompleteLattice.Finset
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Odbas.LineFacts
import Odbas.Moves

/-! Which relations are Dedekind-complete: each set of elements with something after it has something right
after it. -/

namespace Odbas.Complete
open Endorelation
variable {S T : Type*} {R : S → S → Prop}

/-- Another name for each element changes nothing. -/
theorem rename {Q : T → T → Prop} (f : S → T) (all : Function.Surjective f) (h : ∀ a b, R a b ↔ Q (f a) (f b))
    (k : DedekindComplete Q) : DedekindComplete R := fun Z ⟨x, hx⟩ ⟨u, hu⟩ => by
  obtain ⟨v, v1, v2⟩ := k (fun t => ∃ s, Z s ∧ f s = t) ⟨f x, x, hx, rfl⟩ ⟨f u, fun _ ⟨s, hs, e⟩ => e ▸ (h _ _).mp (hu s hs)⟩
  obtain ⟨w, rfl⟩ := all v
  exact ⟨w, fun z hz => (h _ _).mpr (v1 _ ⟨z, hz, rfl⟩), fun t ht => (h _ _).mpr (v2 _ fun _ ⟨s, hs, e⟩ => e ▸ (h _ _).mp (ht s hs))⟩

/-! ### Sets where each part has a limit -/

theorem le [ConditionallyCompleteLattice S] : DedekindComplete ((· ≤ ·) : S → S → Prop) := fun Z h ⟨u, hu⟩ =>
  ⟨sSup {x | Z x}, fun _ hz => le_csSup ⟨u, hu⟩ hz, fun _ hv => csSup_le h hv⟩
theorem ge [ConditionallyCompleteLattice S] : DedekindComplete ((· ≥ ·) : S → S → Prop) := fun Z h ⟨u, hu⟩ =>
  ⟨sInf {x | Z x}, fun _ hz => csInf_le ⟨u, hu⟩ hz, fun _ hv => le_csInf h hv⟩
theorem ge_of_least [LinearOrder S] [WellFoundedLT S] : DedekindComplete ((· ≥ ·) : S → S → Prop) := fun Z h _ =>
  have w := wellFounded_lt (α := S)
  ⟨w.min {x | Z x} h, fun _ hz => not_lt.mp (w.not_lt_min {x | Z x} hz), fun _ hv => hv _ (w.min_mem {x | Z x} h)⟩
/-- With finitely many elements, it is enough that two have a least upper bound. -/
theorem of_sup [Finite S] (sup : S → S → S) (r : ∀ a, R a a) (t : ∀ a b c, R a b → R b c → R a c) (l : ∀ a b, R a (sup a b)) (m : ∀ a b, R b (sup a b))
    (s : ∀ a b c, R a c → R b c → R (sup a b) c) : DedekindComplete R := fun Z ⟨x, hx⟩ _ => by
  -- a least upper bound for each finite part of Z that has x in it
  have step (F : Finset S) (h : ∀ z ∈ F, Z z) : ∃ u, (∀ z ∈ F, R z u) ∧ ∀ v, (∀ z, Z z → R z v) → R u v := by
    classical
    induction F using Finset.induction with
    | empty => exact ⟨x, fun _ h => absurd h (Finset.notMem_empty _), fun v hv => hv x hx⟩
    | insert a F _ ih =>
      obtain ⟨u, u1, u2⟩ := ih fun z hz => h z (Finset.mem_insert_of_mem hz)
      refine ⟨sup a u, fun z hz => ?_, fun v hv => s _ _ _ (hv a (h a (Finset.mem_insert_self a F))) (u2 v hv)⟩
      rcases Finset.mem_insert.mp hz with rfl | hz
      exacts [l _ _, t _ _ _ (u1 z hz) (m _ _)]
  have f : {x | Z x}.Finite := Set.toFinite _
  obtain ⟨u, u1, u2⟩ := step f.toFinset fun z hz => f.mem_toFinset.mp hz
  exact ⟨u, fun z hz => u1 z (f.mem_toFinset.mpr hz), u2⟩

/-! ### The real numbers, and their parts without holes -/

theorem real_le {p : ℝ → Prop} (c : ∀ a b x, p a → p b → a ≤ x → x ≤ b → p x) :
    DedekindComplete ((· ≤ ·) : {x // p x} → {x // p x} → Prop) := fun Z ⟨x, hx⟩ ⟨u, hu⟩ => by
  let Y : Set ℝ := {r | ∃ z, Z z ∧ z.1 = r}
  have bdd : BddAbove Y := ⟨u.1, fun r ⟨z, hz, e⟩ => e ▸ hu z hz⟩
  have mem {z} (hz : Z z) : z.1 ∈ Y := ⟨z, hz, rfl⟩
  have least (v : ℝ) (h : ∀ z, Z z → z.1 ≤ v) : sSup Y ≤ v := csSup_le ⟨_, mem hx⟩ fun r ⟨z, hz, e⟩ => e ▸ h z hz
  exact ⟨⟨sSup Y, c _ _ _ x.2 u.2 (le_csSup bdd (mem hx)) (least _ hu)⟩, fun z hz => le_csSup bdd (mem hz), fun v hv => least _ hv⟩
theorem real_ge {p : ℝ → Prop} (c : ∀ a b x, p a → p b → a ≤ x → x ≤ b → p x) :
    DedekindComplete ((· ≥ ·) : {x // p x} → {x // p x} → Prop) :=
  rename (Q := ((· ≤ ·) : {x // p (-x)} → {x // p (-x)} → Prop)) (fun x => ⟨-x.1, (neg_neg x.1).symm ▸ x.2⟩)
    (fun y => ⟨⟨-y.1, y.2⟩, Subtype.ext (neg_neg _)⟩) (fun a b => show b.1 ≤ a.1 ↔ -a.1 ≤ -b.1 from neg_le_neg_iff.symm)
    (real_le fun a b x ha hb h k => c (-b) (-a) (-x) hb ha (neg_le_neg k) (neg_le_neg h))

/-- Without 0, there is a gap: the negative numbers, and those after. -/
theorem not_real_nonzero_le : ¬ DedekindComplete ((· ≤ ·) : ℝˣ → ℝˣ → Prop) := fun h =>
  Moves.gap Units.val (fun x => x.ne_zero) (fun r h => ⟨Units.mk0 r h, rfl⟩) (fun _ _ => Iff.rfl)
    (h (fun x => x.1 < 0) ⟨-1, by simp⟩ ⟨1, fun z h => (show z.1 ≤ 1 from (le_of_lt h).trans zero_le_one)⟩)
theorem not_real_nonzero_ge : ¬ DedekindComplete ((· ≥ ·) : ℝˣ → ℝˣ → Prop) := fun h =>
  not_real_nonzero_le (rename (fun x => -x) (fun y => ⟨-y, neg_neg y⟩) (fun a b => show a.1 ≤ b.1 ↔ -b.1 ≤ -a.1 from neg_le_neg_iff.symm) h)

/-! ### The rational numbers have a gap at √2 -/

private theorem sq_ne (q : ℚ) : q * q ≠ 2 := fun e => by
  obtain ⟨⟨a, ha⟩, _⟩ := Rat.isSquare_iff.mp ⟨q, e.symm⟩
  have ha : (2 : ℤ) = a * a := ha
  have : a < 2 := by nlinarith
  have : -2 < a := by nlinarith
  interval_cases a <;> omega
theorem not_rat (f : S → ℚ) (g : ∀ r > 0, ∃ x, f x = r) (le : ∀ a b, R a b ↔ f a ≤ f b) : ¬ DedekindComplete R := fun h => by
  simp only [DedekindComplete, le] at h
  obtain ⟨one, h1⟩ := g 1 one_pos
  obtain ⟨two, h2⟩ := g 2 two_pos
  obtain ⟨u, u1, u2⟩ := h (fun x => 0 < f x ∧ f x * f x < 2) ⟨one, by rw [h1]; norm_num⟩
    ⟨two, fun z ⟨p, q⟩ => by rw [h2]; nlinarith⟩
  have l : 1 ≤ f u := h1 ▸ u1 one (by rw [h1]; norm_num)
  have m : f u ≤ 2 := h2 ▸ u2 two fun z ⟨p, q⟩ => by rw [h2]; nlinarith
  rcases lt_or_ge (f u * f u) 2 with k | k
  · obtain ⟨x, hx⟩ := g (f u + (2 - f u * f u) / 5) (by linarith)
    have := u1 x ⟨by rw [hx]; linarith, by rw [hx]; nlinarith⟩
    rw [hx] at this; linarith
  · have k : 2 < f u * f u := lt_of_le_of_ne k fun e => sq_ne (f u) e.symm
    have pos : 0 < f u := by linarith
    obtain ⟨x, hx⟩ := g (f u - (f u * f u - 2) / 4) (by nlinarith)
    have := u2 x fun z ⟨p, q⟩ => by
      rw [hx]; by_contra n
      have : f u - (f u * f u - 2) / 4 < f z := not_le.mp n
      have w : 0 < f u - (f u * f u - 2) / 4 := by nlinarith
      nlinarith [mul_pos (sub_pos.mpr this) (add_pos w p), mul_nonneg (sub_nonneg.mpr m) (sub_nonneg.mpr k.le), sq_nonneg (f u * f u - 2)]
    rw [hx] at this; linarith
theorem not_rat_ge (f : S → ℚ) (g : ∀ r > 0, ∃ x, f x = r) (le : ∀ a b, R a b ↔ f b ≤ f a) : ¬ DedekindComplete R := fun h => by
  simp only [DedekindComplete, le] at h
  obtain ⟨one, h1⟩ := g 1 one_pos
  obtain ⟨two, h2⟩ := g 2 two_pos
  obtain ⟨u, u1, u2⟩ := h (fun x => 0 < f x ∧ 2 < f x * f x) ⟨two, by rw [h2]; norm_num⟩
    ⟨one, fun z ⟨p, q⟩ => by rw [h1]; nlinarith⟩
  have l : 1 ≤ f u := h1 ▸ u2 one fun z ⟨p, q⟩ => by rw [h1]; nlinarith
  have m : f u ≤ 2 := h2 ▸ u1 two (by rw [h2]; norm_num)
  have pos : 0 < f u := by linarith
  rcases lt_or_ge 2 (f u * f u) with k | k
  · have w : 0 < f u - (f u * f u - 2) / 4 := by nlinarith
    obtain ⟨x, hx⟩ := g (f u - (f u * f u - 2) / 4) w
    have := u1 x ⟨by rw [hx]; exact w, by
      rw [hx]; nlinarith [mul_nonneg (sub_nonneg.mpr m) (sub_nonneg.mpr k.le), mul_pos (sub_pos.mpr k) (sub_pos.mpr k)]⟩
    rw [hx] at this; linarith
  · have k : f u * f u < 2 := lt_of_le_of_ne k (sq_ne (f u))
    obtain ⟨x, hx⟩ := g (f u + (2 - f u * f u) / 5) (by linarith)
    have := u2 x fun z ⟨p, q⟩ => by
      rw [hx]; by_contra n
      have : f z < f u + (2 - f u * f u) / 5 := not_le.mp n
      nlinarith
    rw [hx] at this; linarith

/-! ### Steps by a real number -/

section
variable {A : Type*} [AddCommGroup A] [Module ℝ A] [One A] [NeZero (1 : A)]
private theorem rinj {r s : ℝ} (h : r • (1 : A) = s • 1) : r = s := by
  by_contra k
  have : (r - s) • (1 : A) = 0 := by rw [sub_smul, h, sub_self]
  exact one_ne_zero (by rw [← one_smul ℝ (1 : A), ← inv_mul_cancel₀ (sub_ne_zero.mpr k), mul_smul, this, smul_zero])
/-- Each line is like ℝ. -/
theorem step_le : DedekindComplete (RealStep.le : A → A → Prop) := fun Z ⟨x, hx⟩ ⟨u, hu⟩ => by
  have on (r s : ℝ) : RealStep.le (u - r • 1) (u - s • 1) ↔ s ≤ r := by
    constructor
    · rintro ⟨t, ht, e⟩
      have : (t - r) • (1 : A) = (-s) • 1 := by
        rw [sub_smul, neg_smul]; rw [sub_add_eq_add_sub, sub_eq_add_neg, sub_eq_add_neg, add_assoc, add_right_inj] at e
        rw [sub_eq_add_neg]; exact e
      linarith [rinj this]
    · exact fun k => ⟨r - s, sub_nonneg.mpr k, by rw [sub_smul]; abel⟩
  let Y : Set ℝ := {r | Z (u - r • 1)}
  have at_ (z) (hz : Z z) : ∃ r ∈ Y, 0 ≤ r ∧ z = u - r • 1 := by
    obtain ⟨r, hr, e⟩ := hu z hz
    have e : z = u - r • 1 := by rw [← e, add_sub_cancel_right]
    exact ⟨r, show Z _ from e ▸ hz, hr, e⟩
  have bdd : BddBelow Y := ⟨0, fun r hr => (on r 0).mp (by rw [zero_smul, sub_zero]; exact hu _ hr)⟩
  obtain ⟨q, hq, _, rfl⟩ := at_ x hx
  refine ⟨u - sInf Y • 1, fun z hz => ?_, fun v hv => ?_⟩
  · obtain ⟨r, hr, _, rfl⟩ := at_ z hz
    exact (on _ _).mpr (csInf_le bdd hr)
  · obtain ⟨t, _, e⟩ := hv _ hx
    have e : v = u - (q - t) • 1 := by rw [← e, sub_smul]; abel
    rw [e, on]
    exact le_csInf ⟨q, hq⟩ fun r hr => (on _ _).mp (e ▸ hv _ hr)
theorem step_conv (a b : A) : RealStep.le b a ↔ RealStep.le (-a) (-b) :=
  exists_congr fun r => and_congr_right fun _ => by
    rw [neg_add_eq_iff_eq_add, ← sub_eq_add_neg, eq_sub_iff_add_eq, add_comm]
theorem step_ge : DedekindComplete (fun a b : A => RealStep.le b a) :=
  rename (fun x => -x) neg_surjective step_conv step_le
theorem not_step_le {S : Type*} (f : S → A) (n : ∀ x, f x ≠ 0) (g : ∀ y ≠ 0, ∃ x, f x = y) :
    ¬ DedekindComplete (fun a b : S => RealStep.le (f a) (f b)) := fun h => by
  have h (Z : S → Prop) (x) (hx : Z x) (u) (hu : ∀ z, Z z → RealStep.le (f z) (f u)) :
    ∃ u, (∀ z, Z z → RealStep.le (f z) (f u)) ∧ ∀ v, (∀ z, Z z → RealStep.le (f z) (f v)) → RealStep.le (f u) (f v) := h Z ⟨x, hx⟩ ⟨u, hu⟩
  have real {r : ℝ} (k : r ≠ 0) : r • (1 : A) ≠ 0 := fun e => k (rinj (by rw [e, zero_smul]))
  have le {r s : ℝ} : RealStep.le (r • (1 : A)) (s • 1) ↔ r ≤ s :=
    ⟨fun ⟨t, ht, e⟩ => by rw [← add_smul] at e; linarith [rinj e],
     fun k => ⟨s - r, sub_nonneg.mpr k, by rw [← add_smul, add_sub_cancel]⟩⟩
  obtain ⟨a, ha⟩ := g ((-1 : ℝ) • 1) (real (by norm_num))
  obtain ⟨p, hp⟩ := g ((1 : ℝ) • 1) (real one_ne_zero)
  obtain ⟨u, hu, k⟩ := h (fun x => ∃ r < 0, f x = r • 1) a ⟨-1, by norm_num, ha⟩
    p fun z ⟨r, hr, e⟩ => by rw [e, hp, le]; linarith
  obtain ⟨t, _, e⟩ := hu a ⟨-1, by norm_num, ha⟩
  rw [ha, ← add_smul] at e
  generalize -1 + t = s at e
  have s0 : s ≠ 0 := fun h => n u (by rw [← e, h, zero_smul])
  rcases lt_or_gt_of_ne s0 with l | l
  · obtain ⟨x, hx⟩ := g ((s / 2) • 1) (real (by linarith))
    have := hu x ⟨s / 2, by linarith, hx⟩
    rw [hx, ← e, le] at this; linarith
  · obtain ⟨x, hx⟩ := g ((s / 2) • 1) (real (by linarith))
    have := k x fun z ⟨r, hr, e⟩ => by rw [e, hx, le]; linarith
    rw [hx, ← e, le] at this; linarith
theorem not_step_ge {S : Type*} (f : S → A) (n : ∀ x, f x ≠ 0) (g : ∀ y ≠ 0, ∃ x, f x = y) :
    ¬ DedekindComplete (fun a b : S => RealStep.le (f b) (f a)) := fun h =>
  not_step_le (fun x => -f x) (fun x k => n x (neg_eq_zero.mp k)) (fun y hy => (g (-y) (neg_ne_zero.mpr hy)).imp fun x e => by rw [e, neg_neg])
    (by simpa only [← step_conv] using h)
end

/-! ### "Divides", where each ideal is made of the multiples of one number -/

theorem dvd {A : Type*} [CommRing A] [IsPrincipalIdealRing A] : DedekindComplete ((· ∣ ·) : A → A → Prop) := fun Z _ _ => by
  obtain ⟨m, hm⟩ := (IsPrincipalIdealRing.principal (⨅ z : {z // Z z}, Ideal.span {z.1} : Ideal A)).principal
  have mem (x : A) : (∀ z, Z z → z ∣ x) ↔ m ∣ x := by
    rw [← Ideal.mem_span_singleton (y := m), Ideal.span, ← hm, Submodule.mem_iInf]
    exact ⟨fun h z => Ideal.mem_span_singleton.mpr (h z.1 z.2), fun h z hz => Ideal.mem_span_singleton.mp (h ⟨z, hz⟩)⟩
  exact ⟨m, (mem m).mpr dvd_rfl, fun v hv => (mem v).mp hv⟩

/-! ### Limiting parallels -/

open Line Lines in
/-- Two lines that are far apart have four lines in common, which are limiting parallel to both. None of the
four is limiting parallel to all the others. -/
theorem not_limiting_parallel {S : Type} {R' : S → S → Prop} (m : Model (κ := -1) R' Parallel) : ¬ DedekindComplete R' := fun h => by
  let a : Line (-1) := ⟨1, 1, 1, by norm_num⟩
  let b : Line (-1) := ⟨1, 1, -1, by norm_num⟩
  have both (c : Line (-1)) (ha : Parallel a c) (hb : Parallel b c) : ∀ z, z = m.of a ∨ z = m.of b → R' z (m.of c) := by
    rintro _ (rfl | rfl)
    exacts [(m.rel _ _).mpr ha, (m.rel _ _).mpr hb]
  obtain ⟨u, hu, k⟩ := h (fun z => z = m.of a ∨ z = m.of b) ⟨_, .inl rfl⟩
    ⟨m.of ⟨1, 0, 0, by norm_num⟩, both _ (by norm_num [Parallel, dot, a]) (by norm_num [Parallel, dot, b])⟩
  obtain ⟨u, rfl⟩ := m.all u
  have h1 := (m.rel _ _).mp (hu _ (.inl rfl))
  have h2 := (m.rel _ _).mp (hu _ (.inr rfl))
  have h3 := (m.rel _ _).mp (k _ (both ⟨1, 0, 0, by norm_num⟩ (by norm_num [Parallel, dot, a]) (by norm_num [Parallel, dot, b])))
  have h4 := (m.rel _ _).mp (k _ (both ⟨0, 1, 0, by norm_num⟩ (by norm_num [Parallel, dot, a]) (by norm_num [Parallel, dot, b])))
  have h5 := (m.rel _ _).mp (k _ (both ⟨1, -1, 1, by norm_num⟩ (by norm_num [Parallel, dot, a]) (by norm_num [Parallel, dot, b])))
  have h6 := (m.rel _ _).mp (k _ (both ⟨-1, 1, 1, by norm_num⟩ (by norm_num [Parallel, dot, a]) (by norm_num [Parallel, dot, b])))
  simp only [Parallel, dot, a, b, mul_one, one_mul, mul_zero, add_zero, zero_add, mul_neg, neg_mul, neg_neg] at h1 h2 h3 h4 h5 h6
  nlinarith

end Odbas.Complete
