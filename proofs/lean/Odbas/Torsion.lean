import Mathlib.Algebra.GroupWithZero.Units.Basic
import Mathlib.Algebra.Module.Torsion.Field
import Mathlib.Algebra.Order.Group.Basic
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.GroupTheory.FreeGroup.CyclicallyReduced
import Odbas.Groups
import Odbas.Heisenberg
import Odbas.Matrices
import Odbas.OpenInterval
import Odbas.Orders
import Odbas.Repeats
import Odbas.Sizes
import Odbas.Speeds

/-! Groups and monoids where nothing but the neutral element comes back to it by being repeated. -/

namespace Odbas.Torsion
open Binary

/-- a + a + … + a is not 0, unless a is. -/
theorem add {G : Type*} [AddMonoid G] (h : ∀ (n : ℕ) (a : G), (n + 1) • a = 0 → a = 0) : TorsionFree ((· + ·) : G → G → G) :=
  ⟨0, fun a => ⟨add_zero a, zero_add a⟩, fun a n k => h n a (by rwa [Orders.power_add] at k)⟩
theorem mul {G : Type*} [Monoid G] (h : ∀ (n : ℕ) (a : G), a ^ (n + 1) = 1 → a = 1) : TorsionFree ((· * ·) : G → G → G) :=
  ⟨1, fun a => ⟨mul_one a, one_mul a⟩, fun a n k => h n a (by rwa [Orders.power_mul] at k)⟩
theorem module {G : Type*} [AddCommGroup G] [Module ℝ G] : TorsionFree ((· + ·) : G → G → G) := add fun n a h => by
  rw [← Nat.cast_smul_eq_nsmul ℝ] at h
  exact (smul_eq_zero.mp h).resolve_left (by positivity)
theorem number {G : Type*} [Ring G] [NoZeroDivisors G] [CharZero G] : TorsionFree ((· + ·) : G → G → G) := add fun n a h => by
  rw [nsmul_eq_mul] at h
  exact (mul_eq_zero.mp h).resolve_left (by exact_mod_cast n.succ_ne_zero)
theorem free_group : TorsionFree ((· * ·) : FreeGroup Bool → FreeGroup Bool → FreeGroup Bool) := mul fun n a h =>
  (pow_left_injective n.succ_ne_zero).eq_iff.mp (h.trans (one_pow _).symm)
theorem heisenberg : TorsionFree ((· * ·) : Heisenberg → Heisenberg → Heisenberg) := mul fun n a h => by
  have n0 : ((n + 1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast n.succ_ne_zero
  have x : a.x = 0 := (mul_eq_zero.mp ((Heisenberg.pow_x a (n + 1)).symm.trans (congrArg Heisenberg.x h))).resolve_left n0
  have y : ∀ n : ℕ, (a ^ n).y = n * a.y := fun n => by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, Heisenberg.mul_y, ih]; push_cast; ring
  -- without an x, the z add up too
  have z : ∀ n : ℕ, (a ^ n).z = n * a.z := fun n => by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, Heisenberg.mul_z, ih, Heisenberg.pow_x, x]; push_cast; ring
  exact Heisenberg.ext x ((mul_eq_zero.mp ((y (n + 1)).symm.trans (congrArg Heisenberg.y h))).resolve_left n0)
    ((mul_eq_zero.mp ((z (n + 1)).symm.trans (congrArg Heisenberg.z h))).resolve_left n0)

/-- (−1) × (−1) = 1. -/
theorem minus {R : Type*} [MulOneClass R] [HasDistribNeg R] (h : (-1 : R) ≠ 1) : ¬ TorsionFree ((· * ·) : R → R → R) :=
  Repeats.torsion (e := 1) (-1) 1 (fun a => ⟨mul_one a, one_mul a⟩) (by show (-1 : R) * -1 = 1; rw [neg_mul_neg, one_mul]) h
theorem minus_ne {R : Type*} [NonAssocRing R] (h : (1 : R) + 1 ≠ 0) : (-1 : R) ≠ 1 := fun k => h (by
  have e : (1 : R) + 1 = 1 + -1 := by rw [k]
  rw [e, add_neg_cancel])

/-- Half a turn, twice, is a whole turn. -/
theorem circle : ¬ TorsionFree ((· + ·) : AddCircle (2 * Real.pi) → AddCircle (2 * Real.pi) → AddCircle (2 * Real.pi)) := by
  refine Repeats.torsion (e := 0) ((Real.pi : ℝ) : AddCircle (2 * Real.pi)) 1 (fun a => ⟨add_zero a, zero_add a⟩) ?_ fun h => ?_
  · show ((Real.pi : ℝ) : AddCircle (2 * Real.pi)) + (Real.pi : ℝ) = 0
    rw [← AddCircle.coe_add, ← two_mul, AddCircle.coe_period]
  · obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff _).mp h
    rw [zsmul_eq_mul] at hn
    have e : (n : ℝ) * 2 = 1 := mul_right_cancel₀ Real.pi_ne_zero (by linarith)
    have e : n * 2 = 1 := by exact_mod_cast e
    omega
theorem general_linear (n : ℕ) [NeZero n] :
    ¬ TorsionFree ((· * ·) : Matrix.GeneralLinearGroup (Fin n) ℝ → Matrix.GeneralLinearGroup (Fin n) ℝ → Matrix.GeneralLinearGroup (Fin n) ℝ) :=
  minus fun h => by
    have := congrArg (fun a : Matrix.GeneralLinearGroup (Fin n) ℝ => a.1 0 0) h
    norm_num [Units.val_neg] at this
/-- Half a turn of the plane. -/
theorem special_orthogonal : ¬ TorsionFree ((· * ·) : Matrix.specialOrthogonalGroup (Fin 2) ℝ → Matrix.specialOrthogonalGroup (Fin 2) ℝ → Matrix.specialOrthogonalGroup (Fin 2) ℝ) := by
  refine Repeats.torsion (e := 1) (Sizes.half 0 1) 1 (fun a => ⟨mul_one a, one_mul a⟩) ?_ fun h => ?_
  · refine Subtype.ext ?_
    show (Matrix.diagonal _ : Matrix (Fin 2) (Fin 2) ℝ) * Matrix.diagonal _ = 1
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1; funext k; fin_cases k <;> norm_num [Sizes.flip]
  · have := congrArg (fun a : Matrix.specialOrthogonalGroup (Fin 2) ℝ => a.1 0 0) h
    simp only [Sizes.half_apply] at this; norm_num [Sizes.flip] at this

open OpenInterval in
theorem speeds : TorsionFree OpenInterval.addSpeeds := by
  have pos : ∀ (n : ℕ) (a : Speed), 0 < a.1 → 0 < ((n + 1) • a : Speed).1 := fun n a h => by
    induction n with
    | zero => simpa using h
    | succ n ih =>
      rw [succ_nsmul]
      exact div_pos (add_pos ih h) (positive ((n + 1) • a : Speed).2 a.2)
  refine add (G := Speed) fun n a h => ?_
  rcases lt_trichotomy a.1 0 with l | l | l
  · have := pos n (-a) (show 0 < -a.1 by linarith)
    rw [smul_neg, h, neg_zero] at this; exact absurd this (lt_irrefl _)
  · exact Subtype.ext l
  · have := pos n a l; rw [h] at this; exact absurd this (lt_irrefl _)

/-! ### On intervals, where the sum is not always defined -/

theorem interval {p : ℝ → Prop} (zero : p 0) :
    Partial.TorsionFree (fun a b c => a.1 + b.1 = c.1 : {x // p x} → {x // p x} → {x // p x} → Prop) := by
  refine ⟨⟨0, zero⟩, fun a => ⟨add_zero a.1, zero_add a.1⟩, fun a n h => Subtype.ext ?_⟩
  have e : ∀ n x, Partial.Power (fun a b c => a.1 + b.1 = c.1 : {x // p x} → {x // p x} → {x // p x} → Prop) a n x → x.1 = (n + 1) * a.1 := fun n => by
    induction n with
    | zero => rintro x rfl; simp
    | succ n ih => rintro x ⟨y, h, k⟩; rw [← k, ih y h]; push_cast; ring
  have := e n _ h
  exact (mul_eq_zero.mp this.symm).resolve_left (by positivity)
theorem interval_speeds : Partial.TorsionFree Speeds.add := by
  refine ⟨⟨0, by norm_num⟩, fun a => ⟨by show 1 + a.1 * 0 ≠ 0 ∧ (a.1 + 0) / (1 + a.1 * 0) = a.1; simp,
    by show 1 + 0 * a.1 ≠ 0 ∧ (0 + a.1) / (1 + 0 * a.1) = a.1; simp⟩, fun a n h => Subtype.ext ?_⟩
  -- the sign never changes
  have pos : ∀ n x, Partial.Power Speeds.add a n x → (0 < a.1 → 0 < x.1) ∧ (a.1 < 0 → x.1 < 0) := fun n => by
    induction n with
    | zero => rintro x rfl; exact ⟨id, id⟩
    | succ n ih =>
      rintro x ⟨y, h, n0, k⟩
      have q := Speeds.positive y.2 a.2 n0
      rw [← k]
      exact ⟨fun l => div_pos (add_pos ((ih y h).1 l) l) q, fun l => div_neg_of_neg_of_pos (add_neg ((ih y h).2 l) l) q⟩
  have := pos n _ h
  rcases lt_trichotomy a.1 0 with l | l | l
  · exact absurd (this.2 l) (lt_irrefl _)
  · exact l
  · exact absurd (this.1 l) (lt_irrefl _)

end Odbas.Torsion
