import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Odbas.LeftRegular
import Odbas.NearMisses
import Odbas.Radicable
import Odbas.Repeats
import Odbas.Symmetries
import Odbas.Torsion

/-! (]-1;1[, +) -/

namespace binary.interval_11_open.add
open Odbas

private abbrev op : {x : ℝ // -1 < x ∧ x < 1} → {x : ℝ // -1 < x ∧ x < 1} → {x : ℝ // -1 < x ∧ x < 1} → Prop := (fun a b c => a.1 + b.1 = c.1 : {x : ℝ // -1 < x ∧ x < 1} → {x : ℝ // -1 < x ∧ x < 1} → {x : ℝ // -1 < x ∧ x < 1} → Prop)
private def zero : {x : ℝ // -1 < x ∧ x < 1} := ⟨0, by norm_num, by norm_num⟩
private noncomputable def one : {x : ℝ // -1 < x ∧ x < 1} := ⟨3 / 4, by norm_num, by norm_num⟩
private noncomputable def fourth : {x : ℝ // -1 < x ∧ x < 1} := ⟨1 / 4, by norm_num, by norm_num⟩
private noncomputable def half : {x : ℝ // -1 < x ∧ x < 1} := ⟨1 / 2, by norm_num, by norm_num⟩
private noncomputable def most : {x : ℝ // -1 < x ∧ x < 1} := ⟨3 / 4, by norm_num, by norm_num⟩
private theorem neutral : Partial.Neutral op zero := fun a => ⟨add_zero a.1, zero_add a.1⟩
private theorem only {e : {x : ℝ // -1 < x ∧ x < 1}} (n : Partial.Neutral op e) : e = zero :=
  Subtype.ext ((add_zero e.1).symm.trans (n zero).2)
private theorem over {a c : {x : ℝ // -1 < x ∧ x < 1}} (h : 1 ≤ a.1 + 3 / 4) : ¬ op a one c := fun k => by
  have k : a.1 + 3 / 4 = c.1 := k
  linarith [c.2.2]
private theorem two : op fourth fourth half := by show (1 : ℝ) / 4 + 1 / 4 = 1 / 2; norm_num
private theorem three : op fourth half most := by show (1 : ℝ) / 4 + 1 / 2 = 3 / 4; norm_num
private noncomputable def minus : {x : ℝ // -1 < x ∧ x < 1} := ⟨-3 / 4, by norm_num, by norm_num⟩
private theorem cancel : op one minus zero := by show (3 : ℝ) / 4 + -3 / 4 = 0; norm_num
private theorem value {a v : {x : ℝ // -1 < x ∧ x < 1}} {n : ℕ} (h : Partial.Power op a n v) : v.1 = (n + 1) * a.1 := by
  induction n generalizing v with
  | zero => rw [show v = a from h]; push_cast; ring
  | succ n ih =>
    obtain ⟨y, h, k⟩ := h
    have k : y.1 + a.1 = v.1 := k
    rw [← k, ih h]; push_cast; ring
/-- Below a multiple of a that is in the set, all the others are. -/
private theorem inside {a v : {x : ℝ // -1 < x ∧ x < 1}} {m n : ℕ} (h : m ≤ n) (k : v.1 = (n + 1) * a.1) :
    -1 < ((m : ℝ) + 1) * a.1 ∧ ((m : ℝ) + 1) * a.1 < 1 := by
  have h : (m : ℝ) ≤ n := by exact_mod_cast h
  have m0 : (0 : ℝ) ≤ m := m.cast_nonneg
  have := v.2.1
  have := v.2.2
  rcases le_total 0 a.1 with p | p <;> constructor <;> nlinarith [mul_nonneg m0 (abs_nonneg a.1)]
private theorem exact_power {a : {x : ℝ // -1 < x ∧ x < 1}} {n : ℕ} (v : {x : ℝ // -1 < x ∧ x < 1}) (h : v.1 = (n + 1) * a.1) :
    Partial.Power op a n v := by
  induction n generalizing v with
  | zero => exact Subtype.ext (by rw [h]; push_cast; ring)
  | succ n ih =>
    have i := inside (m := n) n.le_succ h
    exact ⟨⟨(n + 1) * a.1, i.1, i.2⟩, ih _ rfl, by
      show (n + 1) * a.1 + a.1 = v.1; rw [h]; push_cast; ring⟩

theorem well_defined :
    Partial.WellDefined (fun a b c => a.1 + b.1 = c.1 : {x : ℝ // -1 < x ∧ x < 1} → {x : ℝ // -1 < x ∧ x < 1} → {x : ℝ // -1 < x ∧ x < 1} → Prop) :=
  by
  rintro a b c d x y rfl rfl h k; exact Subtype.ext (h.symm.trans k)

theorem closed :
    ¬ Partial.Closed (fun a b c => a.1 + b.1 = c.1 : {x : ℝ // -1 < x ∧ x < 1} → {x : ℝ // -1 < x ∧ x < 1} → {x : ℝ // -1 < x ∧ x < 1} → Prop) :=
  fun h => by
  obtain ⟨c, h⟩ := h one one; exact over (by norm_num [one]) h

theorem unital :
    Partial.Unital (fun a b c => a.1 + b.1 = c.1 : {x : ℝ // -1 < x ∧ x < 1} → {x : ℝ // -1 < x ∧ x < 1} → {x : ℝ // -1 < x ∧ x < 1} → Prop) :=
  ⟨zero, neutral, fun _ => only⟩

theorem associative :
    ¬ Partial.Associative (fun a b c => a.1 + b.1 = c.1 : {x : ℝ // -1 < x ∧ x < 1} → {x : ℝ // -1 < x ∧ x < 1} → {x : ℝ // -1 < x ∧ x < 1} → Prop) :=
  fun h => by
  obtain ⟨x, h, _⟩ := (h one one minus one).mpr ⟨zero, cancel, (neutral one).1⟩
  exact over (by norm_num [one]) h

theorem regular :
    Partial.Regular (fun a b c => a.1 + b.1 = c.1 : {x : ℝ // -1 < x ∧ x < 1} → {x : ℝ // -1 < x ∧ x < 1} → {x : ℝ // -1 < x ∧ x < 1} → Prop) :=
  fun a => ⟨⟨-a.1, by linarith [a.2.2], by linarith [a.2.1]⟩, zero, add_neg_cancel a.1, zero_add a.1⟩

theorem left_semimedial :
    ¬ Partial.LeftSemimedial (fun a b c => a.1 + b.1 = c.1 : {x : ℝ // -1 < x ∧ x < 1} → {x : ℝ // -1 < x ∧ x < 1} → {x : ℝ // -1 < x ∧ x < 1} → Prop) :=
  fun h => by
  obtain ⟨x, y, h, _⟩ := (h one minus minus zero).mpr
    ⟨zero, zero, cancel, cancel, (neutral zero).1⟩
  exact over (by norm_num [one]) h

theorem medial :
    ¬ Partial.Medial (fun a b c => a.1 + b.1 = c.1 : {x : ℝ // -1 < x ∧ x < 1} → {x : ℝ // -1 < x ∧ x < 1} → {x : ℝ // -1 < x ∧ x < 1} → Prop) :=
  fun h => left_semimedial fun a b c v => h a a b c v

theorem left_absorbant :
    ¬ Partial.LeftAbsorbant (fun a b c => a.1 + b.1 = c.1 : {x : ℝ // -1 < x ∧ x < 1} → {x : ℝ // -1 < x ∧ x < 1} → {x : ℝ // -1 < x ∧ x < 1} → Prop) :=
  fun ⟨z, h⟩ => by
  have h1 : z.1 + 3 / 4 = z.1 := h one
  linarith

theorem left_unital :
    Partial.LeftUnital (fun a b c => a.1 + b.1 = c.1 : {x : ℝ // -1 < x ∧ x < 1} → {x : ℝ // -1 < x ∧ x < 1} → {x : ℝ // -1 < x ∧ x < 1} → Prop) :=
  ⟨zero, fun a => (neutral a).2, fun e h =>
  Subtype.ext ((add_zero e.1).symm.trans (h zero))⟩

theorem right_unital :
    Partial.RightUnital (fun a b c => a.1 + b.1 = c.1 : {x : ℝ // -1 < x ∧ x < 1} → {x : ℝ // -1 < x ∧ x < 1} → {x : ℝ // -1 < x ∧ x < 1} → Prop) :=
  ⟨zero, fun a => (neutral a).1, fun e h =>
  Subtype.ext ((zero_add e.1).symm.trans (h zero))⟩

theorem left_cancellative :
    Partial.LeftCancellative (fun a b c => a.1 + b.1 = c.1 : {x : ℝ // -1 < x ∧ x < 1} → {x : ℝ // -1 < x ∧ x < 1} → {x : ℝ // -1 < x ∧ x < 1} → Prop) :=
  fun a b c x h k =>
  Subtype.ext (add_left_cancel (h.trans k.symm))

theorem right_cancellative :
    Partial.RightCancellative (fun a b c => a.1 + b.1 = c.1 : {x : ℝ // -1 < x ∧ x < 1} → {x : ℝ // -1 < x ∧ x < 1} → {x : ℝ // -1 < x ∧ x < 1} → Prop) :=
  fun a b c x h k =>
  Subtype.ext (add_right_cancel (h.trans k.symm))

theorem commutative :
    Partial.Commutative (fun a b c => a.1 + b.1 = c.1 : {x : ℝ // -1 < x ∧ x < 1} → {x : ℝ // -1 < x ∧ x < 1} → {x : ℝ // -1 < x ∧ x < 1} → Prop) :=
  fun a b v => by simp only [add_comm]

theorem inversible :
    Partial.Inversible (fun a b c => a.1 + b.1 = c.1 : {x : ℝ // -1 < x ∧ x < 1} → {x : ℝ // -1 < x ∧ x < 1} → {x : ℝ // -1 < x ∧ x < 1} → Prop) :=
  ⟨zero, neutral, fun a => ⟨⟨-a.1, by linarith [a.2.2], by linarith [a.2.1]⟩, add_neg_cancel a.1, neg_add_cancel a.1⟩⟩

theorem left_inversible :
    Partial.LeftInversible (fun a b c => a.1 + b.1 = c.1 : {x : ℝ // -1 < x ∧ x < 1} → {x : ℝ // -1 < x ∧ x < 1} → {x : ℝ // -1 < x ∧ x < 1} → Prop) :=
  ⟨zero, neutral, fun a => ⟨⟨-a.1, by linarith [a.2.2], by linarith [a.2.1]⟩, neg_add_cancel a.1⟩⟩

theorem right_inversible :
    Partial.RightInversible (fun a b c => a.1 + b.1 = c.1 : {x : ℝ // -1 < x ∧ x < 1} → {x : ℝ // -1 < x ∧ x < 1} → {x : ℝ // -1 < x ∧ x < 1} → Prop) :=
  ⟨zero, neutral, fun a => ⟨⟨-a.1, by linarith [a.2.2], by linarith [a.2.1]⟩, add_neg_cancel a.1⟩⟩

theorem weakly_inversible :
    Partial.WeaklyInversible (fun a b c => a.1 + b.1 = c.1 : {x : ℝ // -1 < x ∧ x < 1} → {x : ℝ // -1 < x ∧ x < 1} → {x : ℝ // -1 < x ∧ x < 1} → Prop) :=
  ⟨zero, .inr fun a => (neutral a).1,
  fun a => ⟨⟨-a.1, by linarith [a.2.2], by linarith [a.2.1]⟩, add_neg_cancel a.1, neg_add_cancel a.1⟩⟩

theorem uniquely_regular :
    Partial.UniquelyRegular (fun a b c => a.1 + b.1 = c.1 : {x : ℝ // -1 < x ∧ x < 1} → {x : ℝ // -1 < x ∧ x < 1} → {x : ℝ // -1 < x ∧ x < 1} → Prop) :=
  fun a =>
  ⟨⟨-a.1, by linarith [a.2.2], by linarith [a.2.1]⟩, ⟨⟨zero, add_neg_cancel a.1, zero_add a.1⟩,
    zero, neg_add_cancel a.1, zero_add (-a.1)⟩, fun x ⟨⟨y, h, k⟩, _⟩ => by
    have h : a.1 + x.1 = y.1 := h
    have k : y.1 + a.1 = a.1 := k
    exact Subtype.ext (show x.1 = -a.1 by linarith)⟩

theorem flexible :
    Partial.Flexible (fun a b c => a.1 + b.1 = c.1 : {x : ℝ // -1 < x ∧ x < 1} → {x : ℝ // -1 < x ∧ x < 1} → {x : ℝ // -1 < x ∧ x < 1} → Prop) :=
  fun a b v => by
  constructor
  · rintro ⟨x, h, k⟩; exact ⟨x, (add_comm b.1 a.1).trans h, (add_comm a.1 x.1).trans k⟩
  · rintro ⟨x, h, k⟩; exact ⟨x, (add_comm a.1 b.1).trans h, (add_comm x.1 a.1).trans k⟩

theorem left_alternative :
    ¬ Partial.LeftAlternative (fun a b c => a.1 + b.1 = c.1 : {x : ℝ // -1 < x ∧ x < 1} → {x : ℝ // -1 < x ∧ x < 1} → {x : ℝ // -1 < x ∧ x < 1} → Prop) :=
  fun h => by
  obtain ⟨x, h, _⟩ := (h one minus one).mpr ⟨zero, cancel, (neutral one).1⟩
  exact over (by norm_num [one]) h

theorem right_alternative :
    ¬ Partial.RightAlternative (fun a b c => a.1 + b.1 = c.1 : {x : ℝ // -1 < x ∧ x < 1} → {x : ℝ // -1 < x ∧ x < 1} → {x : ℝ // -1 < x ∧ x < 1} → Prop) :=
  fun h => by
  obtain ⟨x, h, _⟩ := (h one minus one).mp
    ⟨zero, (add_comm _ _).trans cancel, (neutral one).2⟩
  exact over (by norm_num [one]) h

theorem moufang :
    ¬ Partial.Moufang (fun a b c => a.1 + b.1 = c.1 : {x : ℝ // -1 < x ∧ x < 1} → {x : ℝ // -1 < x ∧ x < 1} → {x : ℝ // -1 < x ∧ x < 1} → Prop) :=
  fun h => by
  obtain ⟨x, y, h1, h2, _⟩ := (h one zero minus one).mp
    ⟨zero, zero, cancel, (neutral zero).1, (neutral one).1⟩
  have h1 : 3 / 4 + 0 = x.1 := h1
  exact over (by rw [← h1]; norm_num) h2

theorem right_semimedial :
    ¬ Partial.RightSemimedial (fun a b c => a.1 + b.1 = c.1 : {x : ℝ // -1 < x ∧ x < 1} → {x : ℝ // -1 < x ∧ x < 1} → {x : ℝ // -1 < x ∧ x < 1} → Prop) :=
  fun h => by
  have k := (add_comm _ _).trans cancel
  obtain ⟨x, y, _, h, _⟩ := (h one minus minus zero).mpr ⟨zero, zero, k, k, (neutral zero).1⟩
  exact over (by norm_num [one]) h

theorem right_absorbant :
    ¬ Partial.RightAbsorbant (fun a b c => a.1 + b.1 = c.1 : {x : ℝ // -1 < x ∧ x < 1} → {x : ℝ // -1 < x ∧ x < 1} → {x : ℝ // -1 < x ∧ x < 1} → Prop) :=
  fun ⟨z, h⟩ => by
  have h1 : 3 / 4 + z.1 = z.1 := h one
  linarith

theorem jordan_identity :
    Partial.JordanIdentity (fun a b c => a.1 + b.1 = c.1 : {x : ℝ // -1 < x ∧ x < 1} → {x : ℝ // -1 < x ∧ x < 1} → {x : ℝ // -1 < x ∧ x < 1} → Prop) :=
  fun a b v => by
  constructor
  · rintro ⟨x, y, h1, h2, h3⟩
    have h1 : a.1 + b.1 = x.1 := h1
    have h2 : a.1 + a.1 = y.1 := h2
    have h3 : x.1 + y.1 = v.1 := h3
    exact ⟨y, ⟨b.1 + y.1,
      by rcases le_total 0 a.1 with p | p <;> linarith [a.2.1, a.2.2, b.2.1, b.2.2, v.2.1, v.2.2, x.2.1, x.2.2, y.2.1, y.2.2],
      by rcases le_total 0 a.1 with p | p <;> linarith [a.2.1, a.2.2, b.2.1, b.2.2, v.2.1, v.2.2, x.2.1, x.2.2, y.2.1, y.2.2]⟩,
      h2, rfl, by show a.1 + (b.1 + y.1) = v.1; linarith⟩
  · rintro ⟨x, y, h1, h2, h3⟩
    have h1 : a.1 + a.1 = x.1 := h1
    have h2 : b.1 + x.1 = y.1 := h2
    have h3 : a.1 + y.1 = v.1 := h3
    exact ⟨⟨a.1 + b.1,
      by rcases le_total 0 a.1 with p | p <;> linarith [a.2.1, a.2.2, b.2.1, b.2.2, v.2.1, v.2.2, x.2.1, x.2.2, y.2.1, y.2.2],
      by rcases le_total 0 a.1 with p | p <;> linarith [a.2.1, a.2.2, b.2.1, b.2.2, v.2.1, v.2.2, x.2.1, x.2.2, y.2.1, y.2.2]⟩, x,
      rfl, h1, by show a.1 + b.1 + x.1 = v.1; linarith⟩

theorem power_associative :
    Partial.PowerAssociative (fun a b c => a.1 + b.1 = c.1 : {x : ℝ // -1 < x ∧ x < 1} → {x : ℝ // -1 < x ∧ x < 1} → {x : ℝ // -1 < x ∧ x < 1} → Prop) :=
  fun a m n v => by
  constructor
  · rintro ⟨x, y, h1, h2, h3⟩
    have h1 := value h1
    have h2 := value h2
    have h3 : x.1 + y.1 = v.1 := h3
    exact exact_power _ (by rw [← h3, h1, h2]; push_cast; ring)
  · intro h
    have h := value h
    exact ⟨⟨(m + 1) * a.1, (inside (by omega) h).1, (inside (by omega) h).2⟩,
      ⟨(n + 1) * a.1, (inside (by omega) h).1, (inside (by omega) h).2⟩,
      exact_power _ rfl, exact_power _ rfl, by
      show (m + 1) * a.1 + (n + 1) * a.1 = v.1; rw [h]; push_cast; ring⟩

theorem centerless :
    ¬ Partial.Centerless (fun a b c => a.1 + b.1 = c.1 : {x : ℝ // -1 < x ∧ x < 1} → {x : ℝ // -1 < x ∧ x < 1} → {x : ℝ // -1 < x ∧ x < 1} → Prop) :=
  fun ⟨e, n, h⟩ => by
  have h1 := h one fun a v => by simp only [add_comm]
  have h2 := h zero fun a v => by simp only [add_comm]
  have := congrArg Subtype.val (h1.trans h2.symm); norm_num [one, zero] at this

theorem anticommutative :
    ¬ Partial.Anticommutative (fun a b c => a.1 + b.1 = c.1 : {x : ℝ // -1 < x ∧ x < 1} → {x : ℝ // -1 < x ∧ x < 1} → {x : ℝ // -1 < x ∧ x < 1} → Prop) :=
  fun ⟨e, n, h⟩ => by
  obtain ⟨x, y, h, k, l⟩ := h fourth zero
  have h : 1 / 4 + 0 = x.1 := h
  have k : 0 + 1 / 4 = y.1 := k
  have l : x.1 + y.1 = e.1 := l
  rw [only n] at l
  have l : x.1 + y.1 = 0 := l
  linarith

theorem left_anticommutative :
    ¬ Partial.LeftAnticommutative (fun a b c => a.1 + b.1 = c.1 : {x : ℝ // -1 < x ∧ x < 1} → {x : ℝ // -1 < x ∧ x < 1} → {x : ℝ // -1 < x ∧ x < 1} → Prop) :=
  fun ⟨e, n, h⟩ => by
  obtain ⟨c, ⟨h, _⟩, k⟩ := h fourth
  have h : 1 / 4 + c.1 = e.1 := h
  rw [only n] at h
  have h : 1 / 4 + c.1 = 0 := h
  have k := (k zero fourth).mp (neutral fourth).2
  have k : c.1 + 0 = 1 / 4 := k
  linarith

theorem right_anticommutative :
    ¬ Partial.RightAnticommutative (fun a b c => a.1 + b.1 = c.1 : {x : ℝ // -1 < x ∧ x < 1} → {x : ℝ // -1 < x ∧ x < 1} → {x : ℝ // -1 < x ∧ x < 1} → Prop) :=
  fun ⟨e, n, h⟩ => by
  obtain ⟨c, ⟨h, _⟩, k⟩ := h fourth
  have h : 1 / 4 + c.1 = e.1 := h
  rw [only n] at h
  have h : 1 / 4 + c.1 = 0 := h
  have k := (k zero fourth).mp (neutral fourth).1
  have k : 0 + c.1 = 1 / 4 := k
  linarith

theorem absorbant :
    ¬ Partial.Absorbant (fun a b c => a.1 + b.1 = c.1 : {x : ℝ // -1 < x ∧ x < 1} → {x : ℝ // -1 < x ∧ x < 1} → {x : ℝ // -1 < x ∧ x < 1} → Prop) :=
  fun ⟨z, h⟩ => by
  have h1 : z.1 + 3 / 4 = z.1 := (h one).2
  linarith

theorem idempotent :
    ¬ Partial.Idempotent (fun a b c => a.1 + b.1 = c.1 : {x : ℝ // -1 < x ∧ x < 1} → {x : ℝ // -1 < x ∧ x < 1} → {x : ℝ // -1 < x ∧ x < 1} → Prop) :=
  fun h => by
  have : (1 : ℝ) / 4 + 1 / 4 = 1 / 4 := h fourth
  norm_num at this

theorem conservative :
    ¬ Partial.Conservative (fun a b c => a.1 + b.1 = c.1 : {x : ℝ // -1 < x ∧ x < 1} → {x : ℝ // -1 < x ∧ x < 1} → {x : ℝ // -1 < x ∧ x < 1} → Prop) :=
  fun h => by
  have : (1 : ℝ) / 4 + 1 / 4 = 1 / 4 := (h fourth fourth).elim id id
  norm_num at this

theorem unipotent :
    ¬ Partial.Unipotent (fun a b c => a.1 + b.1 = c.1 : {x : ℝ // -1 < x ∧ x < 1} → {x : ℝ // -1 < x ∧ x < 1} → {x : ℝ // -1 < x ∧ x < 1} → Prop) :=
  fun h => by
  have : (0 : ℝ) + 0 = 1 / 2 := (h fourth zero half).mp two
  norm_num at this

theorem periodic :
    ¬ Partial.Periodic (fun a b c => a.1 + b.1 = c.1 : {x : ℝ // -1 < x ∧ x < 1} → {x : ℝ // -1 < x ∧ x < 1} → {x : ℝ // -1 < x ∧ x < 1} → Prop) :=
  fun ⟨e, n, h⟩ => by
  obtain ⟨k, h⟩ := h fourth
  have h := value h
  rw [only n] at h
  have h : (0 : ℝ) = (k + 1) * (1 / 4) := h
  have := k.cast_nonneg (α := ℝ)
  linarith

theorem left_zeropotent :
    ¬ Partial.LeftZeropotent (fun a b c => a.1 + b.1 = c.1 : {x : ℝ // -1 < x ∧ x < 1} → {x : ℝ // -1 < x ∧ x < 1} → {x : ℝ // -1 < x ∧ x < 1} → Prop) :=
  fun h => by
  have : (1 : ℝ) / 4 + 1 / 4 = 3 / 4 := (h fourth fourth most).mp ⟨half, two, three⟩
  norm_num at this

theorem right_zeropotent :
    ¬ Partial.RightZeropotent (fun a b c => a.1 + b.1 = c.1 : {x : ℝ // -1 < x ∧ x < 1} → {x : ℝ // -1 < x ∧ x < 1} → {x : ℝ // -1 < x ∧ x < 1} → Prop) :=
  fun h => by
  have : (1 : ℝ) / 4 + 1 / 4 = 3 / 4 := (h fourth fourth most).mp
    ⟨half, two, (add_comm _ _).trans three⟩
  norm_num at this

theorem left_unar :
    ¬ Partial.LeftUnar (fun a b c => a.1 + b.1 = c.1 : {x : ℝ // -1 < x ∧ x < 1} → {x : ℝ // -1 < x ∧ x < 1} → {x : ℝ // -1 < x ∧ x < 1} → Prop) :=
  fun h => by
  have : (1 : ℝ) / 4 + 0 = 1 / 2 := (h fourth fourth zero half).mp two
  norm_num at this

theorem right_unar :
    ¬ Partial.RightUnar (fun a b c => a.1 + b.1 = c.1 : {x : ℝ // -1 < x ∧ x < 1} → {x : ℝ // -1 < x ∧ x < 1} → {x : ℝ // -1 < x ∧ x < 1} → Prop) :=
  fun h => by
  have : (0 : ℝ) + 1 / 4 = 1 / 2 := (h fourth fourth zero half).mp two
  norm_num at this

theorem left_zero :
    ¬ Partial.LeftZero (fun a b c => a.1 + b.1 = c.1 : {x : ℝ // -1 < x ∧ x < 1} → {x : ℝ // -1 < x ∧ x < 1} → {x : ℝ // -1 < x ∧ x < 1} → Prop) :=
  fun h => over (a := one) (by norm_num [one]) (h one one)

theorem right_zero :
    ¬ Partial.RightZero (fun a b c => a.1 + b.1 = c.1 : {x : ℝ // -1 < x ∧ x < 1} → {x : ℝ // -1 < x ∧ x < 1} → {x : ℝ // -1 < x ∧ x < 1} → Prop) :=
  fun h => over (a := one) (by norm_num [one]) (h one one)

theorem left_autodistributive :
    ¬ Partial.LeftAutodistributive (fun a b c => a.1 + b.1 = c.1 : {x : ℝ // -1 < x ∧ x < 1} → {x : ℝ // -1 < x ∧ x < 1} → {x : ℝ // -1 < x ∧ x < 1} → Prop) :=
  fun h => by
  -- 1/4 + (0 + 0), which is not (1/4 + 0) + (1/4 + 0)
  obtain ⟨x, y, h, k, l⟩ := (h fourth zero zero fourth).mp ⟨zero, (neutral zero).1, (neutral fourth).1⟩
  have h : 1 / 4 + 0 = x.1 := h
  have k : 1 / 4 + 0 = y.1 := k
  have l : x.1 + y.1 = 1 / 4 := l
  linarith

theorem right_autodistributive :
    ¬ Partial.RightAutodistributive (fun a b c => a.1 + b.1 = c.1 : {x : ℝ // -1 < x ∧ x < 1} → {x : ℝ // -1 < x ∧ x < 1} → {x : ℝ // -1 < x ∧ x < 1} → Prop) :=
  fun h => by
  obtain ⟨x, y, h, k, l⟩ := (h fourth zero zero fourth).mp ⟨zero, (neutral zero).1, (neutral fourth).2⟩
  have h : 0 + 1 / 4 = x.1 := h
  have k : 0 + 1 / 4 = y.1 := k
  have l : x.1 + y.1 = 1 / 4 := l
  linarith

theorem central :
    ¬ Partial.Central (fun a b c => a.1 + b.1 = c.1 : {x : ℝ // -1 < x ∧ x < 1} → {x : ℝ // -1 < x ∧ x < 1} → {x : ℝ // -1 < x ∧ x < 1} → Prop) :=
  fun h => by
  obtain ⟨x, _, h, _⟩ := h one one one; exact over (by norm_num [one]) h

theorem left_divisible :
    ¬ Partial.LeftDivisible (fun a b c => a.1 + b.1 = c.1 : {x : ℝ // -1 < x ∧ x < 1} → {x : ℝ // -1 < x ∧ x < 1} → {x : ℝ // -1 < x ∧ x < 1} → Prop) :=
  fun h => by
  obtain ⟨x, h, _⟩ := h minus one
  have h : x.1 + -3 / 4 = 3 / 4 := h
  linarith [x.2.2]

theorem right_divisible :
    ¬ Partial.RightDivisible (fun a b c => a.1 + b.1 = c.1 : {x : ℝ // -1 < x ∧ x < 1} → {x : ℝ // -1 < x ∧ x < 1} → {x : ℝ // -1 < x ∧ x < 1} → Prop) :=
  fun h => by
  obtain ⟨x, h, _⟩ := h minus one
  have h : -3 / 4 + x.1 = 3 / 4 := h
  linarith [x.2.2]

theorem left_involutory :
    ¬ Partial.LeftInvolutory (fun a b c => a.1 + b.1 = c.1 : {x : ℝ // -1 < x ∧ x < 1} → {x : ℝ // -1 < x ∧ x < 1} → {x : ℝ // -1 < x ∧ x < 1} → Prop) :=
  Repeats.not_closed closed

theorem torsion_free :
    Partial.TorsionFree (fun a b c => a.1 + b.1 = c.1 : {x : ℝ // -1 < x ∧ x < 1} → {x : ℝ // -1 < x ∧ x < 1} → {x : ℝ // -1 < x ∧ x < 1} → Prop) :=
  Torsion.interval (by norm_num)

theorem diassociative :
    ¬ Partial.Diassociative (fun a b c => a.1 + b.1 = c.1 : {x : ℝ // -1 < x ∧ x < 1} → {x : ℝ // -1 < x ∧ x < 1} → {x : ℝ // -1 < x ∧ x < 1} → Prop) :=
  Repeats.not_left_alternative left_alternative

theorem functionally_complete :
    ¬ Partial.FunctionallyComplete (fun a b c => a.1 + b.1 = c.1 : {x : ℝ // -1 < x ∧ x < 1} → {x : ℝ // -1 < x ∧ x < 1} → {x : ℝ // -1 < x ∧ x < 1} → Prop) :=
  Repeats.not_complete_of (z := ⟨0, by norm_num⟩) (b := ⟨1 / 2, by norm_num⟩) (fun v h => Subtype.ext (by
    have h : (0 : ℝ) + 0 = v.1 := h; rw [← h, add_zero])) fun h => by have h := congrArg Subtype.val h; norm_num at h

theorem semisymmetric :
    ¬ Partial.Semisymmetric (fun a b c => a.1 + b.1 = c.1 : {x : ℝ // -1 < x ∧ x < 1} → {x : ℝ // -1 < x ∧ x < 1} → {x : ℝ // -1 < x ∧ x < 1} → Prop) :=
  Partial.not_semisymmetric_of closed

theorem inverse_property :
    ¬ Partial.InverseProperty (fun a b c => a.1 + b.1 = c.1 : {x : ℝ // -1 < x ∧ x < 1} → {x : ℝ // -1 < x ∧ x < 1} → {x : ℝ // -1 < x ∧ x < 1} → Prop) :=
  Partial.not_inverseProperty_of closed

theorem nilpotent :
    ¬ Partial.Nilpotent (fun a b c => a.1 + b.1 = c.1 : {x : ℝ // -1 < x ∧ x < 1} → {x : ℝ // -1 < x ∧ x < 1} → {x : ℝ // -1 < x ∧ x < 1} → Prop) :=
  Partial.not_nilpotent_of closed

theorem solvable :
    ¬ Partial.Solvable (fun a b c => a.1 + b.1 = c.1 : {x : ℝ // -1 < x ∧ x < 1} → {x : ℝ // -1 < x ∧ x < 1} → {x : ℝ // -1 < x ∧ x < 1} → Prop) :=
  Partial.not_solvable_of closed

theorem simple :
    ¬ Partial.Simple (fun a b c => a.1 + b.1 = c.1 : {x : ℝ // -1 < x ∧ x < 1} → {x : ℝ // -1 < x ∧ x < 1} → {x : ℝ // -1 < x ∧ x < 1} → Prop) :=
  Partial.not_simple_of closed

theorem left_regular :
    ¬ Partial.LeftRegular (fun a b c => a.1 + b.1 = c.1 : {x : ℝ // -1 < x ∧ x < 1} → {x : ℝ // -1 < x ∧ x < 1} → {x : ℝ // -1 < x ∧ x < 1} → Prop) :=
  LeftRegular.not_of_unital well_defined right_unital idempotent

theorem radicable :
    Partial.Radicable (fun a b c => a.1 + b.1 = c.1 : {x : ℝ // -1 < x ∧ x < 1} → {x : ℝ // -1 < x ∧ x < 1} → {x : ℝ // -1 < x ∧ x < 1} → Prop) :=
  Radicable.Parts.sum fun a t h p l => ⟨by nlinarith [h.1, h.2], by nlinarith [h.1, h.2]⟩

theorem rigid :
    ¬ Partial.Rigid (fun a b c => a.1 + b.1 = c.1 : {x : ℝ // -1 < x ∧ x < 1} → {x : ℝ // -1 < x ∧ x < 1} → {x : ℝ // -1 < x ∧ x < 1} → Prop) :=
  Symmetries.not_rigid_part (fun x => ⟨-x.1, by linarith [x.2.2], by linarith [x.2.1]⟩) (fun a => Subtype.ext (neg_neg a.1)) (fun a b v h => by show -a.1 + -b.1 = -v.1; rw [← neg_add, h]) (a := ⟨1 / 2, by norm_num⟩) fun h => by have h := congrArg Subtype.val h; norm_num at h

end binary.interval_11_open.add
