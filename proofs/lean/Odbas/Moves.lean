import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.Group.Units
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Rat.Denumerable
import Mathlib.Order.CountableDenseLinearOrder
import Mathlib.Tactic.FieldSimp
import Odbas.LineFacts
import Odbas.Relations

/-! Which relations are homogeneous: a move of the whole set, which changes nothing to the relation, takes any
element to any other. -/

namespace Odbas.Moves
open Endorelation
variable {S T : Type*} {R : S → S → Prop}

theorem of_equiv (h : ∀ a b, ∃ e : S ≃ S, (∀ x y, R x y ↔ R (e x) (e y)) ∧ e a = b) : Homogeneous R := fun a b =>
  (h a b).elim fun e ⟨r, k⟩ => ⟨e, e.symm, ⟨e.symm_apply_apply, e.apply_symm_apply, r⟩, k⟩

/-- Adding c is a move. -/
theorem translation [AddGroup S] (h : ∀ c x y, R x y ↔ R (c + x) (c + y)) : Homogeneous R :=
  of_equiv fun a b => ⟨Equiv.addLeft (b - a), h _, sub_add_cancel b a⟩

theorem conv (h : Homogeneous R) : Homogeneous fun a b => R b a := fun a b =>
  (h a b).elim fun f ⟨g, ⟨p, q, r⟩, e⟩ => ⟨f, g, ⟨p, q, fun _ _ => r _ _⟩, e⟩

/-- From R to "R or equal", and back. -/
theorem weak {W : S → S → Prop} (w : ∀ a b, W a b ↔ R a b ∨ a = b) (h : Homogeneous R) : Homogeneous W := fun a b =>
  (h a b).elim fun f ⟨g, ⟨p, q, r⟩, e⟩ => ⟨f, g, ⟨p, q, fun x y => by
    rw [w, w, r]; exact or_congr_right ⟨congrArg f, fun h => by rw [← p x, h, p]⟩⟩, e⟩
theorem strict {W : S → S → Prop} (i : ∀ a, ¬ R a a) (w : ∀ a b, W a b ↔ R a b ∨ a = b) (h : Homogeneous W) :
    Homogeneous R := fun a b => (h a b).elim fun f ⟨g, ⟨p, q, r⟩, e⟩ => ⟨f, g, ⟨p, q, fun x y => by
    have s (x y) : R x y ↔ W x y ∧ x ≠ y := by
      rw [w]; exact ⟨fun h => ⟨.inl h, fun e => i y (e ▸ h)⟩, fun ⟨h, n⟩ => h.resolve_right n⟩
    rw [s, s, r]; exact and_congr_right fun _ => not_congr ⟨congrArg f, fun h => by rw [← p x, h, p]⟩⟩, e⟩

/-- An element with something after it cannot go to one with nothing after it. -/
theorem not_of_last {a b c : S} (h : R a c) (n : ∀ x, ¬ R b x) : ¬ Homogeneous R := fun k =>
  (k a b).elim fun f ⟨_, ⟨_, _, r⟩, e⟩ => n (f c) (e ▸ (r a c).mp h)

/-- There is a gap in the order after a, and none after b. -/
theorem not_of_gap {a b : S} (Z : S → Prop) (ha : Z a) (u : S) (hu : ∀ z, Z z → R z u)
    (gap : ¬ ∃ u, (∀ z, Z z → R z u) ∧ ∀ v, (∀ z, Z z → R z v) → R u v)
    (no : ∀ Z : S → Prop, Z b → (∃ u, ∀ z, Z z → R z u) → ∃ u, (∀ z, Z z → R z u) ∧ ∀ v, (∀ z, Z z → R z v) → R u v) :
    ¬ Homogeneous R := fun h => by
  obtain ⟨f, g, ⟨p, q, r⟩, rfl⟩ := h a b
  obtain ⟨v, v1, v2⟩ := no (fun x => Z (g x)) (show Z (g (f a)) from (p a).symm ▸ ha)
    ⟨f u, fun z hz => (q z) ▸ (r _ _).mp (hu _ hz)⟩
  refine gap ⟨g v, fun z hz => (r _ _).mpr ?_, fun w hw => (r _ _).mpr ?_⟩
  · rw [q]; exact v1 _ (show Z (g (f z)) from (p z).symm ▸ hz)
  · rw [q]; exact v2 _ fun z hz => (q z) ▸ (r _ _).mp (hw _ hz)

/-! ### Orders -/

section
variable [LinearOrder S] [LinearOrder T]
/-- Each element goes to any other by a move that keeps the order. -/
abbrev Even (S : Type*) [LinearOrder S] : Prop := ∀ a b : S, ∃ e : S ≃o S, e a = b
theorem Even.le (h : Even S) : Homogeneous ((· ≤ ·) : S → S → Prop) :=
  of_equiv fun a b => (h a b).elim fun e k => ⟨e.toEquiv, fun _ _ => e.le_iff_le.symm, k⟩
theorem Even.ge (h : Even S) : Homogeneous ((· ≥ ·) : S → S → Prop) := conv h.le
theorem Even.lt (h : Even S) : Homogeneous ((· < ·) : S → S → Prop) :=
  of_equiv fun a b => (h a b).elim fun e k => ⟨e.toEquiv, fun _ _ => e.lt_iff_lt.symm, k⟩
theorem Even.gt (h : Even S) : Homogeneous ((· > ·) : S → S → Prop) := conv h.lt
theorem Even.rename (e : S ≃o T) (h : Even T) : Even S := fun a b => (h (e a) (e b)).elim fun f k =>
  ⟨(e.trans f).trans e.symm, by simp [k]⟩
end

theorem even_group [AddCommGroup S] [LinearOrder S] [IsOrderedAddMonoid S] : Even S := fun a b =>
  ⟨OrderIso.addLeft (b - a), sub_add_cancel b a⟩
theorem even_rat [LinearOrder S] [Countable S] [DenselyOrdered S] [NoMinOrder S] [NoMaxOrder S] [Nonempty S] : Even S :=
  (Order.iso_of_countable_dense S ℚ).elim fun e => .rename e even_group

/-- ℚ other than 0 has no first and no last element, and there is always one in between: so it has the same order as ℚ. -/
theorem even_rat_nonzero : Even ℚˣ := by
  have : Countable ℚˣ := Units.val_injective.countable
  have part (x y : ℚˣ) (h : x < y) : ∃ z : ℚˣ, x < z ∧ z < y := by
    have h : x.1 < y.1 := h
    obtain ⟨m, a, b⟩ := exists_between h
    by_cases m0 : m = 0
    · obtain ⟨n, c, d⟩ := exists_between a
      exact ⟨Units.mk0 n (by rw [← m0]; exact d.ne), c, d.trans b⟩
    · exact ⟨Units.mk0 m m0, a, b⟩
  have : DenselyOrdered ℚˣ := ⟨fun x y h => part x y h⟩
  have : NoMaxOrder ℚˣ := ⟨fun x => ⟨Units.mk0 (|x.1| + 1) (by positivity), by
    show x.1 < |x.1| + 1; linarith [le_abs_self x.1]⟩⟩
  have : NoMinOrder ℚˣ := ⟨fun x => ⟨Units.mk0 (-(|x.1| + 1)) (neg_ne_zero.mpr (by positivity)), by
    show -(|x.1| + 1) < x.1; linarith [neg_abs_le x.1]⟩⟩
  exact even_rat

/-- 1, 2, 3… take the places of 0, 1, 2… -/
def int_nonzero : {x : ℤ // x ≠ 0} ≃o ℤ where
  toFun x := if 0 < x.1 then x.1 - 1 else x.1
  invFun x := if h : 0 ≤ x then ⟨x + 1, by omega⟩ else ⟨x, by omega⟩
  left_inv x := by
    have := x.2
    rcases lt_or_gt_of_ne this with h | h
    · simp [h.not_gt, h.not_ge]
    · simp [h, show 0 ≤ x.1 - 1 by omega]; omega
  right_inv x := by
    by_cases h : 0 ≤ x
    · simp [h, show 0 < x + 1 by omega]
    · simp [h]; omega
  map_rel_iff' := by
    rintro ⟨a, ha⟩ ⟨b, hb⟩
    simp only [Equiv.coe_fn_mk, Subtype.mk_le_mk]
    split <;> split <;> omega

section
variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
/-- Positive numbers: a product goes from any to any. -/
theorem even_positive : Even {x : K // 0 < x} := fun a b =>
  ⟨{ toFun := fun x => ⟨x.1 * (b.1 / a.1), mul_pos x.2 (div_pos b.2 a.2)⟩
     invFun := fun x => ⟨x.1 * (a.1 / b.1), mul_pos x.2 (div_pos a.2 b.2)⟩
     left_inv := fun x => Subtype.ext (by have := a.2.ne'; have := b.2.ne'; field_simp)
     right_inv := fun x => Subtype.ext (by have := a.2.ne'; have := b.2.ne'; field_simp)
     map_rel_iff' := mul_le_mul_iff_left₀ (div_pos b.2 a.2) },
   Subtype.ext (by have := a.2.ne'; show a.1 * (b.1 / a.1) = b.1; field_simp)⟩

private theorem one_add {c x : K} (hc : -1 < c ∧ c < 1) (hx : -1 < x ∧ x < 1) : 0 < 1 + c * x := by
  nlinarith [mul_pos (sub_pos.mpr hc.2) (sub_pos.mpr hx.2), mul_pos (neg_lt_iff_pos_add.mp hc.1) (neg_lt_iff_pos_add.mp hx.1)]
/-- The sum of two speeds, with c for the speed of light: 1. -/
private def shift (c x : {x : K // -1 < x ∧ x < 1}) : {x : K // -1 < x ∧ x < 1} := ⟨(x.1 + c.1) / (1 + c.1 * x.1), by
  have h := one_add c.2 x.2
  rw [lt_div_iff₀ h, div_lt_one h]
  constructor
  · nlinarith [mul_pos (neg_lt_iff_pos_add.mp c.2.1) (neg_lt_iff_pos_add.mp x.2.1)]
  · nlinarith [mul_pos (sub_pos.mpr c.2.2) (sub_pos.mpr x.2.2)]⟩
private def back (c : {x : K // -1 < x ∧ x < 1}) : {x : K // -1 < x ∧ x < 1} := ⟨-c.1, by linarith [c.2.2], by linarith [c.2.1]⟩
private theorem shift_back (c x : {x : K // -1 < x ∧ x < 1}) : shift (back c) (shift c x) = x := by
  have h := (one_add c.2 x.2).ne'
  have k : 1 - c.1 * c.1 ≠ 0 := by nlinarith [c.2.1, c.2.2]
  have e : 1 + -c.1 * ((x.1 + c.1) / (1 + c.1 * x.1)) = (1 - c.1 * c.1) / (1 + c.1 * x.1) := by field_simp; ring
  refine Subtype.ext ?_
  show ((x.1 + c.1) / (1 + c.1 * x.1) + -c.1) / (1 + -c.1 * ((x.1 + c.1) / (1 + c.1 * x.1))) = x.1
  rw [e, div_eq_iff (div_ne_zero k h)]
  generalize hD : 1 + c.1 * x.1 = D at h
  rw [← sub_eq_add_neg, div_sub' h, mul_div_assoc']
  congr 1; rw [← hD]; ring
private theorem shift_mono (c : {x : K // -1 < x ∧ x < 1}) : Monotone (shift c) := fun x y h => by
  show (x.1 + c.1) / (1 + c.1 * x.1) ≤ (y.1 + c.1) / (1 + c.1 * y.1)
  rw [div_le_div_iff₀ (one_add c.2 x.2) (one_add c.2 y.2)]
  have h : x.1 ≤ y.1 := h
  nlinarith [mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ 1 - c.1 * c.1 by nlinarith [c.2.1, c.2.2])]
theorem even_open : Even {x : K // -1 < x ∧ x < 1} := fun a b => by
  have bb (c : {x : K // -1 < x ∧ x < 1}) : back (back c) = c := Subtype.ext (neg_neg _)
  let e (c : {x : K // -1 < x ∧ x < 1}) : {x : K // -1 < x ∧ x < 1} ≃o {x : K // -1 < x ∧ x < 1} :=
    { toFun := shift c, invFun := shift (back c), left_inv := shift_back c,
      right_inv := fun x => by have := shift_back (back c) x; rwa [bb] at this
      map_rel_iff' := fun {x y} => ⟨fun h => by
        have := shift_mono (back c) h; rwa [Equiv.coe_fn_mk, shift_back, shift_back] at this, fun h => shift_mono c h⟩ }
  -- first to 0, then to b
  have zero (c : {x : K // -1 < x ∧ x < 1}) : e (back c) c = ⟨0, by norm_num, by norm_num⟩ :=
    Subtype.ext (by show (c.1 + -c.1) / _ = 0; rw [add_neg_cancel, zero_div])
  exact ⟨(e (back a)).trans (e (back b)).symm, by
    rw [OrderIso.trans_apply, zero, ← zero b, OrderIso.symm_apply_apply]⟩
end

/-! ### The numbers other than 0, where the real numbers have a gap -/

section
theorem gap {S : Type*} (f : S → ℝ) (n : ∀ x, f x ≠ 0) (g : ∀ r ≠ 0, ∃ x, f x = r) {R : S → S → Prop}
    (le : ∀ a b, R a b ↔ f a ≤ f b) :
    ¬ ∃ u, (∀ z, f z < 0 → R z u) ∧ ∀ v, (∀ z, f z < 0 → R z v) → R u v := by
  simp only [le]
  rintro ⟨u, h, k⟩
  rcases lt_or_gt_of_ne (n u) with l | l
  · obtain ⟨x, hx⟩ := g (f u / 2) (by linarith)
    have := h x (by linarith); linarith
  · obtain ⟨x, hx⟩ := g (f u / 2) (by linarith)
    have := k x fun z hz => by linarith
    linarith
theorem real_nonzero : ¬ Homogeneous ((· ≤ ·) : ℝˣ → ℝˣ → Prop) := by
  refine not_of_gap (a := -1) (b := 1) (fun x => x.1 < 0) (by simp) 1 (fun z h => ?_) ?_ fun Z one ⟨u, hu⟩ => ?_
  · exact (h.le.trans zero_le_one : z.1 ≤ 1)
  · exact gap Units.val (fun x => x.ne_zero) (fun r h => ⟨Units.mk0 r h, rfl⟩) fun _ _ => Iff.rfl
  · let Y : Set ℝ := {r | ∃ z, Z z ∧ z.1 = r}
    have bdd : BddAbove Y := ⟨u.1, fun r ⟨z, hz, e⟩ => e ▸ hu z hz⟩
    have l : 1 ≤ sSup Y := le_csSup bdd (show (1 : ℝ) ∈ Y from ⟨1, one, rfl⟩)
    exact ⟨Units.mk0 (sSup Y) (by linarith), fun z hz => le_csSup bdd (show z.1 ∈ Y from ⟨z, hz, rfl⟩),
      fun v hv => csSup_le (s := Y) ⟨1, 1, one, rfl⟩ fun r ⟨z, hz, e⟩ => e ▸ hv z hz⟩
end

section
variable {A : Type*} [AddCommGroup A] [Module ℝ A] [One A]
theorem step : Homogeneous (RealStep.lt : A → A → Prop) :=
  translation fun c x y => exists_congr fun r => and_congr_right fun _ => by rw [add_assoc, add_right_inj]
/-- The line of the real numbers has a gap at 0, and the line of i has none. -/
theorem not_step {S : Type*} (f : S → A) (inj : Function.Injective f) (n : ∀ x, f x ≠ 0) (g : ∀ y ≠ 0, ∃ x, f x = y)
    {i : A} (one : (1 : A) ≠ 0) (h : ∀ r : ℝ, r • (1 : A) ≠ i) :
    ¬ Homogeneous (fun a b : S => RealStep.le (f a) (f b)) := by
  have rinj {r s : ℝ} (h : r • (1 : A) = s • 1) : r = s := by
    by_contra k
    have : (r - s) • (1 : A) = 0 := by rw [sub_smul, h, sub_self]
    exact one (by rw [← one_smul ℝ (1 : A), ← inv_mul_cancel₀ (sub_ne_zero.mpr k), mul_smul, this, smul_zero])
  have real {r : ℝ} (k : r ≠ 0) : r • (1 : A) ≠ 0 := fun e => k (rinj (by rw [e, zero_smul]))
  have le {r s : ℝ} : RealStep.le (r • (1 : A)) (s • 1) ↔ r ≤ s :=
    ⟨fun ⟨t, ht, e⟩ => by rw [← add_smul] at e; linarith [rinj e],
     fun k => ⟨s - r, sub_nonneg.mpr k, by rw [← add_smul, add_sub_cancel]⟩⟩
  have ne (t : ℝ) : i + t • (1 : A) ≠ 0 := fun e => h (-t) (by rw [neg_smul]; exact (eq_neg_of_add_eq_zero_left e).symm)
  obtain ⟨a, ha⟩ := g ((-1 : ℝ) • 1) (real (by norm_num))
  obtain ⟨p, hp⟩ := g ((1 : ℝ) • 1) (real one_ne_zero)
  obtain ⟨b, hb⟩ := g i (by have := ne 0; rwa [zero_smul, add_zero] at this)
  refine not_of_gap (a := a) (b := b) (fun x => ∃ r < 0, f x = r • 1) ⟨-1, by norm_num, ha⟩ p
    (fun z ⟨r, hr, e⟩ => by rw [e, hp, le]; linarith) ?_ fun Z hZ ⟨u, hu⟩ => ?_
  · rintro ⟨u, hu, k⟩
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
  · -- all of Z is on the line of i
    have on (w : ℝ) (v : S) (hv : f v = i + w • 1) (r : ℝ) : RealStep.le (i + r • 1) (f v) ↔ r ≤ w := by
      rw [hv]; constructor
      · rintro ⟨t, ht, e⟩; rw [add_assoc, add_right_inj, ← add_smul] at e; linarith [rinj e]
      · exact fun k => ⟨w - r, sub_nonneg.mpr k, by rw [add_assoc, ← add_smul, add_sub_cancel]⟩
    have up (v : S) (hv : ∀ z, Z z → RealStep.le (f z) (f v)) : ∃ w : ℝ, f v = i + w • 1 := by
      obtain ⟨t, _, e⟩ := hv b hZ; exact ⟨t, by rw [← e, hb]⟩
    obtain ⟨w, hw⟩ := up u hu
    have down (z : S) (hz : Z z) : ∃ r : ℝ, f z = i + r • 1 := by
      obtain ⟨t, _, e⟩ := hu z hz
      exact ⟨w - t, by rw [sub_smul, ← add_sub_assoc, ← hw, ← e, add_sub_cancel_right]⟩
    let Y : Set ℝ := {r | ∃ z, Z z ∧ f z = i + r • 1}
    have mem : (0 : ℝ) ∈ Y := ⟨b, hZ, by rw [hb, zero_smul, add_zero]⟩
    have bdd : BddAbove Y := ⟨w, fun r ⟨z, hz, e⟩ => (on w u hw r).mp (e ▸ hu z hz)⟩
    obtain ⟨m, hm⟩ := g (i + sSup Y • 1) (ne _)
    refine ⟨m, fun z hz => ?_, fun v hv => ?_⟩
    · obtain ⟨r, e⟩ := down z hz
      rw [e]; exact (on _ m hm r).mpr (le_csSup bdd ⟨z, hz, e⟩)
    · obtain ⟨w', hw'⟩ := up v hv
      rw [hm]; exact (on w' v hw' _).mpr (csSup_le ⟨0, mem⟩ fun r ⟨z, hz, e⟩ => (on w' v hw' r).mp (e ▸ hv z hz))
end

/-! ### Lines -/

noncomputable section
open Line
variable {κ : ℝ}
/-- a·b, with its definition. -/
private theorem dot_eq (a b : Line κ) : a.dot b = a.x * b.x + a.y * b.y + κ * (a.z * b.z) := rfl

/-- The mirror in the middle of two opposite lines. -/
private def across (a b : Line κ) (h : a.dot b = -1) (x : Line κ) : Line κ :=
  ⟨x.x - (x.dot a - x.dot b) / 2 * (a.x - b.x), x.y - (x.dot a - x.dot b) / 2 * (a.y - b.y),
    x.z - (x.dot a - x.dot b) / 2 * (a.z - b.z), by
      have ha := a.unit; have hb := b.unit; have hx := x.unit
      have e := dot_eq x a; have f := dot_eq x b; rw [dot_eq] at h
      generalize x.dot a = p at *; generalize x.dot b = q at *
      linear_combination hx + ((p - q) / 2) ^ 2 * (ha + hb - 2 * h) + (p - q) * (e - f)⟩
/-- The mirror in the middle of two other lines. -/
private def between (a b : Line κ) (h : 1 + a.dot b ≠ 0) (x : Line κ) : Line κ :=
  ⟨(x.dot a + x.dot b) / (1 + a.dot b) * (a.x + b.x) - x.x, (x.dot a + x.dot b) / (1 + a.dot b) * (a.y + b.y) - x.y,
    (x.dot a + x.dot b) / (1 + a.dot b) * (a.z + b.z) - x.z, by
      have ha := a.unit; have hb := b.unit; have hx := x.unit
      have k : (x.dot a + x.dot b) / (1 + a.dot b) * (1 + a.dot b) = x.dot a + x.dot b := div_mul_cancel₀ _ h
      have e := dot_eq x a; have f := dot_eq x b; have g := dot_eq a b
      generalize (x.dot a + x.dot b) / (1 + a.dot b) = t at k ⊢
      generalize x.dot a = p at *; generalize x.dot b = q at *; generalize a.dot b = r at *
      linear_combination hx + t ^ 2 * (ha + hb - 2 * g) + 2 * t * (k + e + f)⟩

/-- A move that takes a to b. It is its own inverse, and keeps the products. -/
theorem mirror (a b : Line κ) : ∃ f : Line κ → Line κ, (∀ x, f (f x) = x) ∧ (∀ x y, (f x).dot (f y) = x.dot y) ∧
    f a = b ∧ ∀ x, f x.reverse = (f x).reverse := by
  have ha := dot_self a; have hb := dot_self b
  have ba := dot_comm b a
  by_cases h : 1 + a.dot b = 0
  · have h : a.dot b = -1 := by linarith
    have d (x c : Line κ) : (across a b h x).dot c = x.dot c - (x.dot a - x.dot b) / 2 * (a.dot c - b.dot c) := by
      simp only [dot_eq (across _ _ _ _), dot_eq _ c, across]; ring
    refine ⟨across a b h, fun x => ?_, fun x y => ?_, ?_, fun x => ?_⟩
    · have m : (across a b h x).dot a - (across a b h x).dot b = -(x.dot a - x.dot b) := by
        rw [d, d, ha, hb, ba, h]; ring
      ext <;> rw [across] <;> simp only [m] <;> simp only [across] <;> ring
    · rw [d, dot_comm a (across a b h y), dot_comm b (across a b h y), dot_comm x (across a b h y), d, d, d, ha, hb, ba, h,
        dot_comm y x, dot_comm a x, dot_comm b x]; ring
    · have m : (a.dot a - a.dot b) / 2 = 1 := by rw [ha, h]; norm_num
      ext <;> simp only [across, m] <;> ring
    · ext <;> simp only [across, reverse_dot] <;> simp only [reverse] <;> ring
  · have d (x c : Line κ) : (between a b h x).dot c = (x.dot a + x.dot b) / (1 + a.dot b) * (a.dot c + b.dot c) - x.dot c := by
      simp only [dot_eq (between _ _ _ _), dot_eq _ c, between]; ring
    have k (x : Line κ) : (x.dot a + x.dot b) / (1 + a.dot b) * (1 + a.dot b) = x.dot a + x.dot b := div_mul_cancel₀ _ h
    refine ⟨between a b h, fun x => ?_, fun x y => ?_, ?_, fun x => ?_⟩
    · have m : (between a b h x).dot a + (between a b h x).dot b = x.dot a + x.dot b := by
        rw [d, d, ha, hb, ba]; linear_combination 2 * k x
      ext <;> rw [between] <;> simp only [m] <;> simp only [between] <;> ring
    · rw [d, dot_comm a (between a b h y), dot_comm b (between a b h y), dot_comm x (between a b h y), d, d, d, ha, hb, ba,
        dot_comm y x, dot_comm a x, dot_comm b x]
      have hx := k x; have hy := k y
      generalize (x.dot a + x.dot b) / (1 + a.dot b) = t at *; generalize (y.dot a + y.dot b) / (1 + a.dot b) = u at *
      linear_combination u * hx + t * hy
    · have m : (a.dot a + a.dot b) / (1 + a.dot b) = 1 := by rw [ha, div_self h]
      ext <;> simp only [between, m] <;> ring
    · ext <;> simp only [between, reverse_dot] <;> simp only [reverse] <;> ring

/-- A relation that only depends on the product of two lines is the same in the mirror. -/
theorem lines {R : Line κ → Line κ → Prop} (h : ∀ a b c d : Line κ, a.dot b = c.dot d → (R a b ↔ R c d)) : Homogeneous R :=
  fun a b => (mirror a b).elim fun f ⟨i, d, e, _⟩ => ⟨f, f, ⟨i, i, fun _ _ => h _ _ _ _ (d _ _).symm⟩, e⟩
theorem undirected {R : Line κ → Line κ → Prop} (h : ∀ a b c d : Line κ, a.dot b = c.dot d → (R a b ↔ R c d)) :
    Homogeneous (Undirected.rel R) := fun s t => by
  obtain ⟨a, rfl⟩ := Quot.exists_rep s; obtain ⟨b, rfl⟩ := Quot.exists_rep t
  obtain ⟨m, i, d, e, v⟩ := mirror a b
  let f : Undirected κ → Undirected κ := Quot.map m fun x _ h => h ▸ v x
  have i (x) : f (f x) = x := by
    obtain ⟨x, rfl⟩ := Quot.exists_rep x; exact congrArg (Quot.mk _) (i x)
  have r (x y) (k : Undirected.rel R x y) : Undirected.rel R (f x) (f y) := by
    obtain ⟨u, v, rfl, rfl, k⟩ := k
    exact ⟨m u, m v, rfl, rfl, (h _ _ _ _ (d u v).symm).mp k⟩
  exact ⟨f, f, ⟨i, i, fun x y => ⟨r x y, fun k => by have := r _ _ k; rwa [i, i] at this⟩⟩, congrArg (Quot.mk _) e⟩
end
end Odbas.Moves
