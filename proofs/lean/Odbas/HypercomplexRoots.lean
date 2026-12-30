import Odbas.Domains
import Odbas.Slices

/-! What holds for the roots of the quaternions, octonions and sedenions that are not negative real
numbers. `f` is the power that a root undoes. -/

namespace Odbas.Hypercomplex.Roots
open Domains PartialUnary
variable {A : Type*} [Hypercomplex A] {f : A → A} {n : ℕ}

theorem no : ¬ NotNegative (-1 : A) := fun h => h (-1) (by norm_num) (by rw [neg_one_smul])
theorem trace_real (r : ℝ) : trace (r • (1 : A)) = 2 * r := by
  refine real_injective (A := A) ?_
  have := star_eq (r • (1 : A))
  rw [star_smul, star_one, eq_sub_iff_add_eq] at this
  rw [← this]; module

variable (p : Power f n) (n2 : 2 ≤ n)
include p

/-- The part that is needed of a number to take its root in a copy of ℂ. -/
theorem in_slice' {a : A} (h : NotNegative a) :
    ∃ u z, u * u = -1 ∧ slice u z = a ∧ root n a = slice u (z ^ (1 / n : ℂ)) := by
  obtain ⟨i, hi⟩ := p.unit
  obtain ⟨u, z, hu, im, rfl⟩ := in_slice hi a
  refine ⟨u, z, hu, rfl, root_slice hu p.ne im fun e => ?_⟩
  by_contra l
  refine h z.re (not_le.mp l) ?_
  rw [slice, e, zero_smul, add_zero]
theorem back {a : A} (h : NotNegative a) : f (root n a) = a := by
  obtain ⟨u, z, hu, rfl, e⟩ := in_slice' p h
  rw [e, p.same hu, ComplexRoots.root_pow p.ne]
theorem real {r : ℝ} (h : 0 ≤ r) : on NotNegative (root n) (r ^ n • (1 : A)) (r • 1) := by
  obtain ⟨i, hi⟩ := p.unit
  refine ⟨fun s hs e => ?_, root_real hi p.ne h⟩
  have := real_injective e
  linarith [pow_nonneg h n]
theorem one : on NotNegative (root n) (1 : A) 1 := by simpa using real p zero_le_one
theorem hasFixedPoint : HasFixedPoint (on NotNegative (root n : A → A)) := ⟨1, one p⟩
theorem not_constant : ¬ Constant (on NotNegative (root n : A → A)) :=
  Domains.not_constant (one p) (b := -1) fun h => no h.1
theorem not_unipotent : ¬ Unipotent (on NotNegative (root n : A → A)) := Domains.not_unipotent (one p) (one p) no
theorem injective : Injective (on NotNegative (root n : A → A)) := fun a b x ⟨h, e⟩ ⟨k, i⟩ => by
  rw [← back p h, e, ← i, back p k]
theorem not_even : ¬ Even (on NotNegative (root n : A → A)) := Domains.not_even (one p) fun h => no h.1
theorem not_odd : ¬ Odd (on NotNegative (root n : A → A)) := Domains.not_odd (one p) fun h => no h.1
theorem not_periodic : ¬ Periodic (on NotNegative (root n : A → A)) := Domains.not_periodic (injective p) (one p)
/-- i has a root, but i × i has none. -/
theorem not_multiplicative : ¬ Multiplicative (on NotNegative (root n : A → A)) := by
  obtain ⟨i, hi⟩ := p.unit
  have d : NotNegative i := fun r _ => not_real hi r
  exact Domains.not_multiplicative (value d) (value d) fun h => no (hi ▸ h.1)

include n2
theorem two : ¬ on NotNegative (root n) ((2 : ℝ) • (1 : A)) ((2 : ℝ) • 1) := fun ⟨h, e⟩ => by
  obtain ⟨i, hi⟩ := p.unit
  have b := back p h
  rw [e, ← slice_real i, p.same hi, ← Complex.ofReal_pow, slice_real, slice_real] at b
  have b := real_injective b
  have : (2 : ℝ) ^ 1 < 2 ^ n := pow_lt_pow_right₀ one_lt_two n2
  linarith
theorem not_idempotent : ¬ Idempotent (on NotNegative (root n : A → A)) :=
  Domains.not_idempotent (real p zero_le_two) (two p n2)
theorem not_additive : ¬ Additive (on NotNegative (root n : A → A)) :=
  Domains.not_additive (one p) (one p) fun h => two p n2 (by
    rwa [show (1 : A) + 1 = (2 : ℝ) • 1 by module] at h)
/-- No root has a negative real part. -/
theorem trace_nonneg {a x : A} (h : on NotNegative (root n) a x) : 0 ≤ trace x := by
  obtain ⟨u, z, hu, rfl, e⟩ := in_slice' p h.1
  rw [← h.2, e, trace_slice hu]
  linarith [ComplexRoots.root_re n2 z]
theorem not_surjective : ¬ Surjective (on NotNegative (root n : A → A)) := fun h => by
  obtain ⟨x, h⟩ := h ((-1 : ℝ) • 1)
  have := trace_nonneg p n2 h
  rw [trace_real] at this; norm_num at this
/-- −1 + i has a root, but it is not a root itself, and so taking roots never comes back to it. -/
theorem not_potent : ¬ Potent (on NotNegative (root n : A → A)) := by
  obtain ⟨i, hi⟩ := p.unit
  have d : NotNegative (slice i ⟨-1, 1⟩) := fun r _ e => by
    rw [← slice_real i] at e
    have := congrArg Complex.im (slice_injective hi e); norm_num at this
  refine not_potent_of_injective (injective p) (value d) fun y h => ?_
  have := trace_nonneg p n2 h
  rw [trace_slice hi] at this; norm_num at this

end Odbas.Hypercomplex.Roots
