import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Odbas.LeftRegular
import Odbas.Octonions
import Odbas.Radicable
import Odbas.RealSymmetries
import Odbas.Repeats
import Odbas.Symmetries
import Odbas.Torsion

/-! (𝕊*, ×) -/

namespace binary.sedenion_nonzero.mul
open Odbas

private abbrev op (a b c : {a : Odbas.Sedenion // a ≠ 0}) : Prop := a.1 * b.1 = c.1
private noncomputable abbrev one : {a : Odbas.Sedenion // a ≠ 0} := ⟨1, one_ne_zero⟩
private noncomputable abbrev two : {a : Odbas.Sedenion // a ≠ 0} := ⟨Hypercomplex.real 2, (Hypercomplex.real_zero 2).mpr two_ne_zero⟩
private noncomputable abbrev y : {a : Odbas.Sedenion // a ≠ 0} := ⟨Sedenion.y, Sedenion.y_ne⟩
private noncomputable abbrev z : {a : Odbas.Sedenion // a ≠ 0} := ⟨Sedenion.z, Sedenion.z_ne⟩
/-- 1 + z: as y z = 0, y (1 + z) is y. -/
private noncomputable abbrev w : {a : Odbas.Sedenion // a ≠ 0} := ⟨1 + Sedenion.z, fun h => by
  have := congrArg (·.1.1.re) h; norm_num [Sedenion.z] at this⟩
private theorem w_one : w ≠ one := fun h =>
  Sedenion.z_ne (add_eq_left.mp (congrArg Subtype.val h))
private theorem y_w : op y w y := by show Sedenion.y * (1 + Sedenion.z) = _; rw [mul_add, mul_one, Sedenion.y_mul_z, add_zero]
private theorem w_y : op w y y := by show (1 + Sedenion.z) * Sedenion.y = _; rw [add_mul, one_mul, Sedenion.z_mul_y, add_zero]
private theorem at_one (a : {a : Odbas.Sedenion // a ≠ 0}) : op a one a := mul_one a.1
private theorem one_at (a : {a : Odbas.Sedenion // a ≠ 0}) : op one a a := one_mul a.1
private theorem neutral : Partial.Neutral op one := fun a => ⟨at_one a, one_at a⟩
private theorem same {a b c d : {a : Odbas.Sedenion // a ≠ 0}} (h : op a b c) (g : op a b d) : c = d := Subtype.ext (h.symm.trans g)
private theorem only {e : {a : Odbas.Sedenion // a ≠ 0}} (h : Partial.Neutral op e) : e = one := same (one_at e) (h one).1
private theorem two_two : ¬ op two two two := Hypercomplex.square_ne
private theorem two_one : two ≠ one := fun h => two_two (h ▸ at_one one)
private theorem four_one : ¬ op two two one := fun h => by
  have : Hypercomplex.real (2 * 2) = Hypercomplex.real 1 :=
    (Hypercomplex.real_mul 2 2).symm.trans (h.trans (one_smul ℝ _).symm)
  rw [Hypercomplex.real_eq] at this; norm_num at this
private theorem no_y_z (c : {a : Odbas.Sedenion // a ≠ 0}) : ¬ op y z c := fun h => c.2 (h.symm.trans Sedenion.y_mul_z)
private theorem no_z_y (c : {a : Odbas.Sedenion // a ≠ 0}) : ¬ op z y c := fun h => c.2 (h.symm.trans Sedenion.z_mul_y)
private noncomputable abbrev inv (a : {a : Odbas.Sedenion // a ≠ 0}) : {a : Odbas.Sedenion // a ≠ 0} := ⟨a.1⁻¹, fun h =>
  one_ne_zero ((Hypercomplex.mul_inv a.2).symm.trans (by rw [h, mul_zero]))⟩
private theorem mul_inv (a : {a : Odbas.Sedenion // a ≠ 0}) : op a (inv a) one := Hypercomplex.mul_inv a.2
private theorem inv_mul (a : {a : Odbas.Sedenion // a ≠ 0}) : op (inv a) a one := Hypercomplex.inv_mul a.2
/-- The square of y is not 0: it is −2. -/
private noncomputable abbrev yy : {a : Odbas.Sedenion // a ≠ 0} := ⟨Sedenion.y * Sedenion.y, by
  rw [Sedenion.y_mul_y, Hypercomplex.real_zero]; norm_num⟩
private noncomputable abbrev yyz : {a : Odbas.Sedenion // a ≠ 0} := ⟨Sedenion.y * Sedenion.y * Sedenion.z, by
  rw [Sedenion.y_mul_y, Hypercomplex.real, Hypercomplex.scale_left, one_mul]
  exact smul_ne_zero (by norm_num) Sedenion.z_ne⟩
private noncomputable abbrev zyy : {a : Odbas.Sedenion // a ≠ 0} := ⟨Sedenion.z * (Sedenion.y * Sedenion.y), by
  rw [Sedenion.y_mul_y, Hypercomplex.real, Hypercomplex.scale_right, mul_one]
  exact smul_ne_zero (by norm_num) Sedenion.z_ne⟩
private theorem power_ne (a : {a : Odbas.Sedenion // a ≠ 0}) (n : ℕ) : Binary.power (· * ·) a.1 n ≠ 0 := by
  induction n with
  | zero => exact a.2
  | succ n ih => exact Hypercomplex.along_ne (Hypercomplex.along_power a.1 n) a.2 ih
private theorem power (a : {a : Odbas.Sedenion // a ≠ 0}) (n : ℕ) (x : {a : Odbas.Sedenion // a ≠ 0}) :
    Partial.Power op a n x ↔ Binary.power (· * ·) a.1 n = x.1 := by
  induction n generalizing x with
  | zero => exact Subtype.ext_iff.trans eq_comm
  | succ n ih =>
    constructor
    · rintro ⟨p, h, g⟩; exact (congrArg (· * a.1) ((ih p).mp h)).trans g
    · exact fun h => ⟨⟨_, power_ne a n⟩, (ih _).mpr rfl, h⟩
private theorem power_two (n : ℕ) : Binary.power (· * ·) two.1 n = Hypercomplex.real (2 ^ (n + 1)) := by
  induction n with
  | zero => simp [Binary.power]
  | succ n ih => exact (congrArg (· * two.1) ih).trans (by rw [Hypercomplex.real_mul, ← pow_succ])
private theorem not_left (e : {a : Odbas.Sedenion // a ≠ 0}) (h : ∀ a, op e a e) : False :=
  e.2 <| by
    have : e.1 * Hypercomplex.real 2 = e.1 := h two
    rw [Hypercomplex.real, two_smul, mul_add, mul_one, add_eq_left] at this; exact this
private theorem not_right (e : {a : Odbas.Sedenion // a ≠ 0}) (h : ∀ a, op a e e) : False :=
  e.2 <| by
    have : Hypercomplex.real 2 * e.1 = e.1 := h two
    rw [Hypercomplex.real, two_smul, add_mul, one_mul, add_eq_left] at this; exact this
private noncomputable abbrev i : {a : Odbas.Sedenion // a ≠ 0} := ⟨Hypercomplex.up Octonion.i, (Hypercomplex.up_eq _ 0).not.mpr Octonion.i_ne⟩
private noncomputable abbrev j : {a : Odbas.Sedenion // a ≠ 0} := ⟨Hypercomplex.up Octonion.j, (Hypercomplex.up_eq _ 0).not.mpr Octonion.j_ne⟩
private theorem up_ne {a b : Octonion} (h : a ≠ 0) (g : b ≠ 0) : Hypercomplex.up a * Hypercomplex.up b ≠ 0 := by
  rw [Hypercomplex.up_mul]; exact (Hypercomplex.up_eq _ 0).not.mpr (mul_ne_zero h g)
private noncomputable abbrev ij : {a : Odbas.Sedenion // a ≠ 0} := ⟨i.1 * j.1, up_ne Octonion.i_ne Octonion.j_ne⟩
private noncomputable abbrev ii : {a : Odbas.Sedenion // a ≠ 0} := ⟨i.1 * i.1, up_ne Octonion.i_ne Octonion.i_ne⟩
private theorem iij_ne : ii.1 * j.1 ≠ 0 := by
  rw [show ii.1 = Hypercomplex.up (Octonion.i * Octonion.i) from Hypercomplex.up_mul _ _]
  exact up_ne (mul_ne_zero Octonion.i_ne Octonion.i_ne) Octonion.j_ne
private theorem jii_ne : j.1 * ii.1 ≠ 0 := by
  rw [show ii.1 = Hypercomplex.up (Octonion.i * Octonion.i) from Hypercomplex.up_mul _ _]
  exact up_ne Octonion.j_ne (mul_ne_zero Octonion.i_ne Octonion.i_ne)

theorem closed :
    ¬ Partial.Closed (fun a b c => a.1 * b.1 = c.1 : {a : Odbas.Sedenion // a ≠ 0} → {a : Odbas.Sedenion // a ≠ 0} → {a : Odbas.Sedenion // a ≠ 0} → Prop) :=
  fun h => (h y z).elim no_y_z

theorem unital :
    Partial.Unital (fun a b c => a.1 * b.1 = c.1 : {a : Odbas.Sedenion // a ≠ 0} → {a : Odbas.Sedenion // a ≠ 0} → {a : Odbas.Sedenion // a ≠ 0} → Prop) :=
  ⟨one, neutral, fun _ => only⟩

theorem left_unital :
    Partial.LeftUnital (fun a b c => a.1 * b.1 = c.1 : {a : Odbas.Sedenion // a ≠ 0} → {a : Odbas.Sedenion // a ≠ 0} → {a : Odbas.Sedenion // a ≠ 0} → Prop) :=
  ⟨one, one_at, fun e h => same (at_one e) (h one)⟩

theorem right_unital :
    Partial.RightUnital (fun a b c => a.1 * b.1 = c.1 : {a : Odbas.Sedenion // a ≠ 0} → {a : Odbas.Sedenion // a ≠ 0} → {a : Odbas.Sedenion // a ≠ 0} → Prop) :=
  ⟨one, at_one, fun e h => same (one_at e) (h one)⟩

theorem inversible :
    Partial.Inversible (fun a b c => a.1 * b.1 = c.1 : {a : Odbas.Sedenion // a ≠ 0} → {a : Odbas.Sedenion // a ≠ 0} → {a : Odbas.Sedenion // a ≠ 0} → Prop) :=
  ⟨one, neutral, fun a => ⟨inv a, mul_inv a, inv_mul a⟩⟩

theorem left_inversible :
    Partial.LeftInversible (fun a b c => a.1 * b.1 = c.1 : {a : Odbas.Sedenion // a ≠ 0} → {a : Odbas.Sedenion // a ≠ 0} → {a : Odbas.Sedenion // a ≠ 0} → Prop) :=
  ⟨one, neutral, fun a => ⟨inv a, inv_mul a⟩⟩

theorem right_inversible :
    Partial.RightInversible (fun a b c => a.1 * b.1 = c.1 : {a : Odbas.Sedenion // a ≠ 0} → {a : Odbas.Sedenion // a ≠ 0} → {a : Odbas.Sedenion // a ≠ 0} → Prop) :=
  ⟨one, neutral, fun a => ⟨inv a, mul_inv a⟩⟩

theorem weakly_inversible :
    Partial.WeaklyInversible (fun a b c => a.1 * b.1 = c.1 : {a : Odbas.Sedenion // a ≠ 0} → {a : Odbas.Sedenion // a ≠ 0} → {a : Odbas.Sedenion // a ≠ 0} → Prop) :=
  ⟨one, .inl one_at, fun a => ⟨inv a, mul_inv a, inv_mul a⟩⟩

theorem regular :
    Partial.Regular (fun a b c => a.1 * b.1 = c.1 : {a : Odbas.Sedenion // a ≠ 0} → {a : Odbas.Sedenion // a ≠ 0} → {a : Odbas.Sedenion // a ≠ 0} → Prop) :=
  fun a => ⟨inv a, one, mul_inv a, one_at a⟩

theorem uniquely_regular :
    ¬ Partial.UniquelyRegular (fun a b c => a.1 * b.1 = c.1 : {a : Odbas.Sedenion // a ≠ 0} → {a : Odbas.Sedenion // a ≠ 0} → {a : Odbas.Sedenion // a ≠ 0} → Prop) :=
  fun h => Sedenion.not_uniquelyRegular fun a => by
  rcases eq_or_ne a 0 with rfl | n
  · exact ⟨0, ⟨by simp, by simp⟩, fun y ⟨_, g⟩ => by simpa using g.symm⟩
  obtain ⟨x, ⟨⟨p, h1, h2⟩, q, h3, h4⟩, u⟩ := h ⟨a, n⟩
  have h1 : a * x.1 = p.1 := h1
  have h3 : x.1 * a = q.1 := h3
  refine ⟨x.1, ⟨?_, ?_⟩, fun v ⟨g1, g2⟩ => ?_⟩
  · show a * x.1 * a = a; rw [h1]; exact h2
  · show x.1 * a * x.1 = x.1; rw [h3]; exact h4
  have g1 : a * v * a = a := g1
  have g2 : v * a * v = v := g2
  have av : a * v ≠ 0 := fun e => n (by rw [← g1, e, zero_mul])
  have v0 : v ≠ 0 := fun e => av (by rw [e, mul_zero])
  have va : v * a ≠ 0 := fun e => v0 (by rw [← g2, e, zero_mul])
  exact congrArg Subtype.val (u ⟨v, v0⟩ ⟨⟨⟨_, av⟩, rfl, g1⟩, ⟨_, va⟩, rfl, g2⟩)

theorem left_cancellative :
    ¬ Partial.LeftCancellative (fun a b c => a.1 * b.1 = c.1 : {a : Odbas.Sedenion // a ≠ 0} → {a : Odbas.Sedenion // a ≠ 0} → {a : Odbas.Sedenion // a ≠ 0} → Prop) :=
  fun h => w_one (h y w one y y_w (at_one y))

theorem right_cancellative :
    ¬ Partial.RightCancellative (fun a b c => a.1 * b.1 = c.1 : {a : Odbas.Sedenion // a ≠ 0} → {a : Odbas.Sedenion // a ≠ 0} → {a : Odbas.Sedenion // a ≠ 0} → Prop) :=
  fun h => w_one (h y w one y w_y (one_at y))

theorem associative :
    ¬ Partial.Associative (fun a b c => a.1 * b.1 = c.1 : {a : Odbas.Sedenion // a ≠ 0} → {a : Odbas.Sedenion // a ≠ 0} → {a : Odbas.Sedenion // a ≠ 0} → Prop) :=
  fun h => by
  obtain ⟨x, h, _⟩ := (h y y z yyz).mp ⟨yy, rfl, rfl⟩; exact no_y_z x h

theorem flexible :
    Partial.Flexible (fun a b c => a.1 * b.1 = c.1 : {a : Odbas.Sedenion // a ≠ 0} → {a : Odbas.Sedenion // a ≠ 0} → {a : Odbas.Sedenion // a ≠ 0} → Prop) :=
  fun a b v => by
  have f : a.1 * b.1 * a.1 = a.1 * (b.1 * a.1) := Sedenion.flexible a.1 b.1
  constructor
  · rintro ⟨x, h, g⟩
    have h : a.1 * (b.1 * a.1) = v.1 := by rw [← f, show a.1 * b.1 = x.1 from h]; exact g
    exact ⟨⟨b.1 * a.1, fun e => v.2 (by rw [← h, e, mul_zero])⟩, rfl, h⟩
  · rintro ⟨x, h, g⟩
    have h : a.1 * b.1 * a.1 = v.1 := by rw [f, show b.1 * a.1 = x.1 from h]; exact g
    exact ⟨⟨a.1 * b.1, fun e => v.2 (by rw [← h, e, zero_mul])⟩, rfl, h⟩

theorem commutative :
    ¬ Partial.Commutative (fun a b c => a.1 * b.1 = c.1 : {a : Odbas.Sedenion // a ≠ 0} → {a : Odbas.Sedenion // a ≠ 0} → {a : Odbas.Sedenion // a ≠ 0} → Prop) :=
  fun h => Octonion.ij <| by
  have : j.1 * i.1 = i.1 * j.1 := (h i j ij).mp rfl
  rw [Hypercomplex.up_mul, Hypercomplex.up_mul, Hypercomplex.up_eq] at this; exact this.symm

theorem anticommutative :
    ¬ Partial.Anticommutative (fun a b c => a.1 * b.1 = c.1 : {a : Odbas.Sedenion // a ≠ 0} → {a : Odbas.Sedenion // a ≠ 0} → {a : Odbas.Sedenion // a ≠ 0} → Prop) :=
  fun ⟨e, h, p⟩ => by
  obtain rfl := only h
  obtain ⟨x, u, h1, h2, h3⟩ := p two one
  rw [← same (at_one two) h1, ← same (one_at two) h2] at h3; exact four_one h3

theorem left_anticommutative :
    ¬ Partial.LeftAnticommutative (fun a b c => a.1 * b.1 = c.1 : {a : Odbas.Sedenion // a ≠ 0} → {a : Odbas.Sedenion // a ≠ 0} → {a : Odbas.Sedenion // a ≠ 0} → Prop) :=
  fun ⟨e, h, p⟩ => by
  obtain rfl := only h
  obtain ⟨c, ⟨h1, _⟩, h2⟩ := p two
  rw [same (at_one c) ((h2 one two).mp (one_at two))] at h1; exact four_one h1

theorem right_anticommutative :
    ¬ Partial.RightAnticommutative (fun a b c => a.1 * b.1 = c.1 : {a : Odbas.Sedenion // a ≠ 0} → {a : Odbas.Sedenion // a ≠ 0} → {a : Odbas.Sedenion // a ≠ 0} → Prop) :=
  fun ⟨e, h, p⟩ => by
  obtain rfl := only h
  obtain ⟨c, ⟨h1, _⟩, h2⟩ := p two
  rw [same (one_at c) ((h2 one two).mp (at_one two))] at h1; exact four_one h1

theorem absorbant :
    ¬ Partial.Absorbant (fun a b c => a.1 * b.1 = c.1 : {a : Odbas.Sedenion // a ≠ 0} → {a : Odbas.Sedenion // a ≠ 0} → {a : Odbas.Sedenion // a ≠ 0} → Prop) :=
  fun ⟨e, h⟩ => not_left e fun a => (h a).2

theorem left_absorbant :
    ¬ Partial.LeftAbsorbant (fun a b c => a.1 * b.1 = c.1 : {a : Odbas.Sedenion // a ≠ 0} → {a : Odbas.Sedenion // a ≠ 0} → {a : Odbas.Sedenion // a ≠ 0} → Prop) :=
  fun ⟨e, h⟩ => not_left e h

theorem right_absorbant :
    ¬ Partial.RightAbsorbant (fun a b c => a.1 * b.1 = c.1 : {a : Odbas.Sedenion // a ≠ 0} → {a : Odbas.Sedenion // a ≠ 0} → {a : Odbas.Sedenion // a ≠ 0} → Prop) :=
  fun ⟨e, h⟩ => not_right e h

theorem idempotent :
    ¬ Partial.Idempotent (fun a b c => a.1 * b.1 = c.1 : {a : Odbas.Sedenion // a ≠ 0} → {a : Odbas.Sedenion // a ≠ 0} → {a : Odbas.Sedenion // a ≠ 0} → Prop) :=
  fun h => two_two (h two)

theorem conservative :
    ¬ Partial.Conservative (fun a b c => a.1 * b.1 = c.1 : {a : Odbas.Sedenion // a ≠ 0} → {a : Odbas.Sedenion // a ≠ 0} → {a : Odbas.Sedenion // a ≠ 0} → Prop) :=
  fun h => (h two two).elim two_two two_two

theorem unipotent :
    ¬ Partial.Unipotent (fun a b c => a.1 * b.1 = c.1 : {a : Odbas.Sedenion // a ≠ 0} → {a : Odbas.Sedenion // a ≠ 0} → {a : Odbas.Sedenion // a ≠ 0} → Prop) :=
  fun h => four_one ((h two one one).mpr (at_one one))

theorem periodic :
    ¬ Partial.Periodic (fun a b c => a.1 * b.1 = c.1 : {a : Odbas.Sedenion // a ≠ 0} → {a : Odbas.Sedenion // a ≠ 0} → {a : Odbas.Sedenion // a ≠ 0} → Prop) :=
  fun ⟨e, h, p⟩ => by
  obtain rfl := only h
  obtain ⟨n, hn⟩ := p two
  have hn := (power_two n).symm.trans ((power two n one).mp hn)
  have : (2 : ℝ) ^ (n + 1) = 1 := Hypercomplex.real_injective (hn.trans (one_smul ℝ _).symm)
  exact absurd this (one_lt_pow₀ one_lt_two n.succ_ne_zero).ne'

theorem left_zeropotent :
    ¬ Partial.LeftZeropotent (fun a b c => a.1 * b.1 = c.1 : {a : Odbas.Sedenion // a ≠ 0} → {a : Odbas.Sedenion // a ≠ 0} → {a : Odbas.Sedenion // a ≠ 0} → Prop) :=
  fun h => by
  obtain ⟨x, h1, h2⟩ := (h one two one).mpr (at_one one)
  exact two_one (same (at_one two) (same h1 (at_one one) ▸ h2))

theorem right_zeropotent :
    ¬ Partial.RightZeropotent (fun a b c => a.1 * b.1 = c.1 : {a : Odbas.Sedenion // a ≠ 0} → {a : Odbas.Sedenion // a ≠ 0} → {a : Odbas.Sedenion // a ≠ 0} → Prop) :=
  fun h => by
  obtain ⟨x, h1, h2⟩ := (h one two one).mpr (at_one one)
  exact two_one (same (one_at two) (same h1 (at_one one) ▸ h2))

theorem well_defined :
    Partial.WellDefined (fun a b c => a.1 * b.1 = c.1 : {a : Odbas.Sedenion // a ≠ 0} → {a : Odbas.Sedenion // a ≠ 0} → {a : Odbas.Sedenion // a ≠ 0} → Prop) :=
  by
  rintro a b c d x y rfl rfl h g; exact same h g

theorem left_unar :
    ¬ Partial.LeftUnar (fun a b c => a.1 * b.1 = c.1 : {a : Odbas.Sedenion // a ≠ 0} → {a : Odbas.Sedenion // a ≠ 0} → {a : Odbas.Sedenion // a ≠ 0} → Prop) :=
  fun h => two_one (same (one_at two) ((h one one two one).mp (at_one one)))

theorem right_unar :
    ¬ Partial.RightUnar (fun a b c => a.1 * b.1 = c.1 : {a : Odbas.Sedenion // a ≠ 0} → {a : Odbas.Sedenion // a ≠ 0} → {a : Odbas.Sedenion // a ≠ 0} → Prop) :=
  fun h => two_one (same (at_one two) ((h one one two one).mp (at_one one)))

theorem left_zero :
    ¬ Partial.LeftZero (fun a b c => a.1 * b.1 = c.1 : {a : Odbas.Sedenion // a ≠ 0} → {a : Odbas.Sedenion // a ≠ 0} → {a : Odbas.Sedenion // a ≠ 0} → Prop) :=
  fun h => two_one (same (one_at two) (h one two))

theorem right_zero :
    ¬ Partial.RightZero (fun a b c => a.1 * b.1 = c.1 : {a : Odbas.Sedenion // a ≠ 0} → {a : Odbas.Sedenion // a ≠ 0} → {a : Odbas.Sedenion // a ≠ 0} → Prop) :=
  fun h => two_one (same (at_one two) (h two one))

theorem left_autodistributive :
    ¬ Partial.LeftAutodistributive (fun a b c => a.1 * b.1 = c.1 : {a : Odbas.Sedenion // a ≠ 0} → {a : Odbas.Sedenion // a ≠ 0} → {a : Odbas.Sedenion // a ≠ 0} → Prop) :=
  fun h => by
  obtain ⟨p, q, h1, h2, h3⟩ := (h two one one two).mp ⟨one, at_one one, at_one two⟩
  rw [same h1 (at_one two), same h2 (at_one two)] at h3; exact two_two h3

theorem right_autodistributive :
    ¬ Partial.RightAutodistributive (fun a b c => a.1 * b.1 = c.1 : {a : Odbas.Sedenion // a ≠ 0} → {a : Odbas.Sedenion // a ≠ 0} → {a : Odbas.Sedenion // a ≠ 0} → Prop) :=
  fun h => by
  obtain ⟨p, q, h1, h2, h3⟩ := (h two one one two).mp ⟨one, at_one one, one_at two⟩
  rw [same h1 (one_at two), same h2 (one_at two)] at h3; exact two_two h3

theorem power_associative :
    Partial.PowerAssociative (fun a b c => a.1 * b.1 = c.1 : {a : Odbas.Sedenion // a ≠ 0} → {a : Odbas.Sedenion // a ≠ 0} → {a : Odbas.Sedenion // a ≠ 0} → Prop) :=
  fun a m n v => by
  have p : Binary.power (· * ·) a.1 m * Binary.power (· * ·) a.1 n = Binary.power (· * ·) a.1 (m + n + 1) :=
    Hypercomplex.powerAssociative a.1 m n
  simp only [power]
  constructor
  · rintro ⟨x, z, h, i, g⟩; rw [← p, h, i]; exact g
  · exact fun h => ⟨⟨_, power_ne a m⟩, ⟨_, power_ne a n⟩, rfl, rfl, p.trans h⟩

theorem moufang :
    ¬ Partial.Moufang (fun a b c => a.1 * b.1 = c.1 : {a : Odbas.Sedenion // a ≠ 0} → {a : Odbas.Sedenion // a ≠ 0} → {a : Odbas.Sedenion // a ≠ 0} → Prop) :=
  fun h => by
  obtain ⟨x, _, h, _⟩ := (h y one z yyz).mpr ⟨y, yy, at_one y, rfl, rfl⟩; exact no_y_z x h

theorem left_alternative :
    ¬ Partial.LeftAlternative (fun a b c => a.1 * b.1 = c.1 : {a : Odbas.Sedenion // a ≠ 0} → {a : Odbas.Sedenion // a ≠ 0} → {a : Odbas.Sedenion // a ≠ 0} → Prop) :=
  fun h => by
  obtain ⟨x, h, _⟩ := (h y z yyz).mp ⟨yy, rfl, rfl⟩; exact no_y_z x h

theorem right_alternative :
    ¬ Partial.RightAlternative (fun a b c => a.1 * b.1 = c.1 : {a : Odbas.Sedenion // a ≠ 0} → {a : Odbas.Sedenion // a ≠ 0} → {a : Odbas.Sedenion // a ≠ 0} → Prop) :=
  fun h => by
  obtain ⟨x, h, _⟩ := (h y z zyy).mpr ⟨yy, rfl, rfl⟩; exact no_z_y x h

theorem left_semimedial :
    ¬ Partial.LeftSemimedial (fun a b c => a.1 * b.1 = c.1 : {a : Odbas.Sedenion // a ≠ 0} → {a : Odbas.Sedenion // a ≠ 0} → {a : Odbas.Sedenion // a ≠ 0} → Prop) :=
  fun h => Octonion.iij <| by
  obtain ⟨p, q, h1, h2, h3⟩ := (h i j one ⟨ii.1 * j.1, iij_ne⟩).mp ⟨ii, j, rfl, at_one j, rfl⟩
  rw [← same (at_one i) h2] at h3
  have h3 : p.1 * i.1 = i.1 * i.1 * j.1 := h3
  rw [show p.1 = i.1 * j.1 from h1.symm] at h3
  simp only [Hypercomplex.up_mul, Hypercomplex.up_eq] at h3
  rw [mul_one, mul_one]; exact h3.symm

theorem right_semimedial :
    ¬ Partial.RightSemimedial (fun a b c => a.1 * b.1 = c.1 : {a : Odbas.Sedenion // a ≠ 0} → {a : Odbas.Sedenion // a ≠ 0} → {a : Odbas.Sedenion // a ≠ 0} → Prop) :=
  fun h => Octonion.jii <| by
  obtain ⟨p, q, h1, h2, h3⟩ := (h i one j ⟨j.1 * ii.1, jii_ne⟩).mp ⟨j, ii, one_at j, rfl, rfl⟩
  rw [← same (one_at i) h1] at h3
  have h3 : i.1 * q.1 = j.1 * (i.1 * i.1) := h3
  rw [show q.1 = j.1 * i.1 from h2.symm] at h3
  simp only [Hypercomplex.up_mul, Hypercomplex.up_eq] at h3
  rw [one_mul, one_mul]; exact h3.symm

theorem medial :
    ¬ Partial.Medial (fun a b c => a.1 * b.1 = c.1 : {a : Odbas.Sedenion // a ≠ 0} → {a : Odbas.Sedenion // a ≠ 0} → {a : Odbas.Sedenion // a ≠ 0} → Prop) :=
  fun h => left_semimedial fun a b c v => h a a b c v

theorem jordan_identity :
    Partial.JordanIdentity (fun a b c => a.1 * b.1 = c.1 : {a : Odbas.Sedenion // a ≠ 0} → {a : Odbas.Sedenion // a ≠ 0} → {a : Odbas.Sedenion // a ≠ 0} → Prop) :=
  fun a b v => by
  have f : a.1 * b.1 * (a.1 * a.1) = a.1 * (b.1 * (a.1 * a.1)) :=
    Hypercomplex.jordanIdentity Sedenion.flexible a.1 b.1
  have aa : a.1 * a.1 ≠ 0 := power_ne a 1
  constructor
  · rintro ⟨x, s, h, i, g⟩
    have h : a.1 * (b.1 * (a.1 * a.1)) = v.1 := by
      rw [← f, show a.1 * b.1 = x.1 from h, show a.1 * a.1 = s.1 from i]; exact g
    exact ⟨⟨_, aa⟩, ⟨b.1 * (a.1 * a.1), fun e => v.2 (by rw [← h, e, mul_zero])⟩, rfl, rfl, h⟩
  · rintro ⟨s, x, i, h, g⟩
    have h : a.1 * b.1 * (a.1 * a.1) = v.1 := by
      rw [f, show a.1 * a.1 = s.1 from i, show b.1 * s.1 = x.1 from h]; exact g
    exact ⟨⟨a.1 * b.1, fun e => v.2 (by rw [← h, e, zero_mul])⟩, ⟨_, aa⟩, rfl, rfl, h⟩

theorem central :
    ¬ Partial.Central (fun a b c => a.1 * b.1 = c.1 : {a : Odbas.Sedenion // a ≠ 0} → {a : Odbas.Sedenion // a ≠ 0} → {a : Odbas.Sedenion // a ≠ 0} → Prop) :=
  fun h => by
  obtain ⟨p, q, h1, h2, h3⟩ := h two one one
  rw [same h1 (at_one two), same h2 (at_one one)] at h3; exact two_one (same (at_one two) h3)

theorem left_divisible :
    ¬ Partial.LeftDivisible (fun a b c => a.1 * b.1 = c.1 : {a : Odbas.Sedenion // a ≠ 0} → {a : Odbas.Sedenion // a ≠ 0} → {a : Odbas.Sedenion // a ≠ 0} → Prop) :=
  fun h => by
  obtain ⟨x, _, u⟩ := h y y; exact w_one ((u w w_y).trans (u one (one_at y)).symm)

theorem right_divisible :
    ¬ Partial.RightDivisible (fun a b c => a.1 * b.1 = c.1 : {a : Odbas.Sedenion // a ≠ 0} → {a : Odbas.Sedenion // a ≠ 0} → {a : Odbas.Sedenion // a ≠ 0} → Prop) :=
  fun h => by
  obtain ⟨x, _, u⟩ := h y y; exact w_one ((u w y_w).trans (u one (at_one y)).symm)

theorem centerless :
    ¬ Partial.Centerless (fun a b c => a.1 * b.1 = c.1 : {a : Odbas.Sedenion // a ≠ 0} → {a : Odbas.Sedenion // a ≠ 0} → {a : Odbas.Sedenion // a ≠ 0} → Prop) :=
  fun ⟨e, n, h⟩ => two_one ((h two fun a v => by
    have : two.1 * a.1 = a.1 * two.1 := (Hypercomplex.scale_left 2 1 a.1).trans (by
      rw [one_mul]; exact ((Hypercomplex.scale_right 2 a.1 1).trans (by rw [mul_one])).symm)
    show two.1 * a.1 = v.1 ↔ a.1 * two.1 = v.1
    rw [this]).trans (only n))

theorem left_involutory :
    ¬ Partial.LeftInvolutory (fun a b c => a.1 * b.1 = c.1 : {a : Odbas.Sedenion // a ≠ 0} → {a : Odbas.Sedenion // a ≠ 0} → {a : Odbas.Sedenion // a ≠ 0} → Prop) :=
  Repeats.not_closed closed

theorem torsion_free :
    ¬ Partial.TorsionFree (fun a b c => a.1 * b.1 = c.1 : {a : Odbas.Sedenion // a ≠ 0} → {a : Odbas.Sedenion // a ≠ 0} → {a : Odbas.Sedenion // a ≠ 0} → Prop) :=
  Repeats.partial_torsion (e := ⟨1, one_ne_zero⟩) well_defined ⟨-1, neg_ne_zero.mpr one_ne_zero⟩ 1 (fun a => ⟨mul_one a.1, one_mul a.1⟩)
    ⟨_, rfl, (by rw [neg_mul_neg, one_mul] : (-1 : Odbas.Sedenion) * -1 = 1)⟩ fun h => Torsion.minus_ne (R := Odbas.Sedenion) (fun h => by
      have h : (2 : ℝ) • (1 : Odbas.Sedenion) = 0 := by rw [two_smul]; exact h
      exact (smul_ne_zero two_ne_zero one_ne_zero) h) (congrArg Subtype.val h)

theorem diassociative :
    ¬ Partial.Diassociative (fun a b c => a.1 * b.1 = c.1 : {a : Odbas.Sedenion // a ≠ 0} → {a : Odbas.Sedenion // a ≠ 0} → {a : Odbas.Sedenion // a ≠ 0} → Prop) :=
  Repeats.not_left_alternative left_alternative

theorem functionally_complete :
    ¬ Partial.FunctionallyComplete (fun a b c => a.1 * b.1 = c.1 : {a : Odbas.Sedenion // a ≠ 0} → {a : Odbas.Sedenion // a ≠ 0} → {a : Odbas.Sedenion // a ≠ 0} → Prop) :=
  Repeats.not_complete_of (z := ⟨1, one_ne_zero⟩) (b := ⟨-1, neg_ne_zero.mpr one_ne_zero⟩) (fun v h => Subtype.ext (by
    have h : (1 : Odbas.Sedenion) * 1 = v.1 := h; rw [← h, mul_one])) fun h => Torsion.minus_ne (R := Odbas.Sedenion) (fun h => by
      have h : (2 : ℝ) • (1 : Odbas.Sedenion) = 0 := by rw [two_smul]; exact h
      exact (smul_ne_zero two_ne_zero one_ne_zero) h) (congrArg Subtype.val h)

theorem semisymmetric :
    ¬ Partial.Semisymmetric (fun a b c => a.1 * b.1 = c.1 : {a : Odbas.Sedenion // a ≠ 0} → {a : Odbas.Sedenion // a ≠ 0} → {a : Odbas.Sedenion // a ≠ 0} → Prop) :=
  Partial.not_semisymmetric_of closed

theorem inverse_property :
    ¬ Partial.InverseProperty (fun a b c => a.1 * b.1 = c.1 : {a : Odbas.Sedenion // a ≠ 0} → {a : Odbas.Sedenion // a ≠ 0} → {a : Odbas.Sedenion // a ≠ 0} → Prop) :=
  Partial.not_inverseProperty_of closed

theorem nilpotent :
    ¬ Partial.Nilpotent (fun a b c => a.1 * b.1 = c.1 : {a : Odbas.Sedenion // a ≠ 0} → {a : Odbas.Sedenion // a ≠ 0} → {a : Odbas.Sedenion // a ≠ 0} → Prop) :=
  Partial.not_nilpotent_of closed

theorem solvable :
    ¬ Partial.Solvable (fun a b c => a.1 * b.1 = c.1 : {a : Odbas.Sedenion // a ≠ 0} → {a : Odbas.Sedenion // a ≠ 0} → {a : Odbas.Sedenion // a ≠ 0} → Prop) :=
  Partial.not_solvable_of closed

theorem simple :
    ¬ Partial.Simple (fun a b c => a.1 * b.1 = c.1 : {a : Odbas.Sedenion // a ≠ 0} → {a : Odbas.Sedenion // a ≠ 0} → {a : Odbas.Sedenion // a ≠ 0} → Prop) :=
  Partial.not_simple_of closed

theorem left_regular :
    ¬ Partial.LeftRegular (fun a b c => a.1 * b.1 = c.1 : {a : Odbas.Sedenion // a ≠ 0} → {a : Odbas.Sedenion // a ≠ 0} → {a : Odbas.Sedenion // a ≠ 0} → Prop) :=
  LeftRegular.not_of_unital well_defined right_unital idempotent

theorem radicable :
    Partial.Radicable (fun a b c => a.1 * b.1 = c.1 : {a : Odbas.Sedenion // a ≠ 0} → {a : Odbas.Sedenion // a ≠ 0} → {a : Odbas.Sedenion // a ≠ 0} → Prop) :=
  Radicable.Parts.nonzero (i := (⟨⟨⟨0, 1, 0, 0⟩, 0⟩, 0⟩ : Sedenion)) (by ext <;> simp)

theorem rigid :
    ¬ Partial.Rigid (fun a b c => a.1 * b.1 = c.1 : {a : Odbas.Sedenion // a ≠ 0} → {a : Odbas.Sedenion // a ≠ 0} → {a : Odbas.Sedenion // a ≠ 0} → Prop) :=
  Symmetries.pairs_nonzero

end binary.sedenion_nonzero.mul
