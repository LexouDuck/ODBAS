import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum
import Odbas.Analysis
import Odbas.ComplexAsymptotes
import Odbas.ComplexOrbits
import Odbas.ComplexRoots
import Odbas.FarAway
import Odbas.SumsProducts
import Odbas.Twice

/-! (ℂ, ⁴√…) -/

namespace unary.complex.fourth_root
open Odbas Odbas.ComplexRoots Complex

private noncomputable def f (a : ℂ) : ℂ := a ^ (1 / 4 : ℂ)
private theorem root (a : ℂ) : f a ^ 4 = a := by
  have := root_pow (n := 4) (by decide) a; push_cast at this; exact this
private theorem real {r : ℝ} (h : 0 ≤ r) : f (r ^ 4 : ℝ) = r := by
  have := root_real (n := 4) (by decide) h; push_cast at this; rw [f]; push_cast; exact this
private theorem zero : f 0 = 0 := by have := real le_rfl; norm_num at this; exact this
private theorem one : f 1 = 1 := one_cpow _
private theorem sixteen : f 16 = 2 := by
  have := real zero_le_two; push_cast at this; rwa [show (2 : ℂ) ^ 4 = 16 by norm_num] at this
private theorem injective' {a b : ℂ} (h : f a = f b) : a = b := by
  rw [← root a, h, root]
/-- (−1) ^ (1/4) is a turn of 45°. -/
private theorem minus : f (-1) ≠ -1 := fun h => by
  have := root_re (n := 4) (by decide) (-1); push_cast at this
  rw [show (-1 : ℂ) ^ (1 / 4 : ℂ) = -1 from h] at this; norm_num at this

theorem well_defined : Unary.WellDefined (fun a => a ^ (1 / 4 : ℂ) : ℂ → ℂ) :=
  fun _ _ h => by rw [h]

theorem closed : Unary.Closed (fun a => a ^ (1 / 4 : ℂ) : ℂ → ℂ) := fun _ => ⟨_, rfl⟩

theorem has_fixed_point : Unary.HasFixedPoint (fun a => a ^ (1 / 4 : ℂ) : ℂ → ℂ) := ⟨1, one⟩

theorem identity : ¬ Unary.Identity (fun a => a ^ (1 / 4 : ℂ) : ℂ → ℂ) :=
  fun h => by have := sixteen.symm.trans (h 16); norm_num at this

theorem constant : ¬ Unary.Constant (fun a => a ^ (1 / 4 : ℂ) : ℂ → ℂ) :=
  fun h => zero_ne_one (zero.symm.trans ((h 0 1).trans one))

theorem involutive : ¬ Unary.Involutive (fun a => a ^ (1 / 4 : ℂ) : ℂ → ℂ) := fun h => by
  have e : f (f 16) = 16 := h 16
  have := root (f 16); rw [e, sixteen] at this; norm_num at this

theorem idempotent : ¬ Unary.Idempotent (fun a => a ^ (1 / 4 : ℂ) : ℂ → ℂ) := fun h => by
  have e : f (f 16) = f 16 := h 16
  have := root 2; rw [sixteen] at e; rw [e] at this; norm_num at this

theorem unipotent : ¬ Unary.Unipotent (fun a => a ^ (1 / 4 : ℂ) : ℂ → ℂ) :=
  fun h => zero_ne_one (α := ℂ) <| by
  have e : f (f 0) = f (f 1) := h 0 1
  rwa [zero, zero, one, one] at e

theorem potent : ¬ Unary.Potent (fun a => a ^ (1 / 4 : ℂ) : ℂ → ℂ) := fun h => by
  -- from 16 to 2, and then between 1 and 2
  have step {r : ℝ} (h : 1 < r ∧ r ≤ 2) : ∃ s : ℝ, (1 < s ∧ s < 2) ∧ f r = s := by
    have r0 : 0 ≤ r := by linarith
    have e : (r ^ (1 / 4 : ℝ)) ^ 4 = r := by
      have := Real.rpow_inv_natCast_pow r0 (n := 4) (by decide)
      push_cast at this; rwa [one_div]
    have s1 : 1 < r ^ (1 / 4 : ℝ) := Real.one_lt_rpow h.1 (by norm_num)
    refine ⟨r ^ (1 / 4 : ℝ), ⟨s1, ?_⟩, ?_⟩
    · by_contra k
      have := pow_le_pow_left₀ zero_le_two (not_lt.mp k) 4; norm_num [e] at this; linarith
    · have := real (r := r ^ (1 / 4 : ℝ)) (by linarith); rwa [e] at this
  have low : ∀ n, ∃ r : ℝ, (1 < r ∧ r < 2) ∧ Unary.power f 16 (n + 2) = r := fun n => by
    induction n with
    | zero =>
      obtain ⟨s, l, e⟩ := step (r := 2) (by norm_num)
      refine ⟨s, l, ?_⟩
      show f (f 16) = (s : ℂ); rw [sixteen]; exact_mod_cast e
    | succ n ih =>
      obtain ⟨r, l, e⟩ := ih
      obtain ⟨s, m, k⟩ := step ⟨l.1, l.2.le⟩
      exact ⟨s, m, (congrArg f e).trans k⟩
  obtain ⟨n, h⟩ := h 16
  obtain ⟨r, l, e⟩ := low n
  have : r = 2 := by exact_mod_cast e.symm.trans (h.trans sixteen)
  exact l.2.ne this

theorem injective : Unary.Injective (fun a => a ^ (1 / 4 : ℂ) : ℂ → ℂ) :=
  fun _ _ n h => n (injective' h)

theorem surjective : ¬ Unary.Surjective (fun a => a ^ (1 / 4 : ℂ) : ℂ → ℂ) := fun h => by
  -- the real part of a fourth root is not negative
  obtain ⟨x, h⟩ := h (-1)
  have := root_re (n := 4) (by decide) x; push_cast at this
  rw [show x ^ (1 / 4 : ℂ) = -1 from h] at this; norm_num at this

theorem even : ¬ Unary.Even (fun a => a ^ (1 / 4 : ℂ) : ℂ → ℂ) :=
  fun h => by have := injective' (h 1); norm_num at this

theorem odd : ¬ Unary.Odd (fun a => a ^ (1 / 4 : ℂ) : ℂ → ℂ) :=
  fun h => minus ((h 1).trans (congrArg Neg.neg one))

theorem periodic : ¬ Unary.Periodic (fun a => a ^ (1 / 4 : ℂ) : ℂ → ℂ) :=
  fun ⟨p, n, h⟩ => n (by have := injective' (h 0); rwa [zero_add] at this)

theorem additive : ¬ Unary.Additive (fun a => a ^ (1 / 4 : ℂ) : ℂ → ℂ) := fun h => by
  have e : f (1 + 1) = f 1 + f 1 := h 1 1
  have := root (1 + 1); rw [e, one] at this; norm_num at this

theorem multiplicative : ¬ Unary.Multiplicative (fun a => a ^ (1 / 4 : ℂ) : ℂ → ℂ) := fun h => by
  -- if ⁴√−1 × ⁴√−1 were ⁴√1 = 1, the fourth power of ⁴√−1 would be 1
  have e : f (-1 * -1) = f (-1) * f (-1) := h (-1) (-1)
  rw [show (-1 * -1 : ℂ) = 1 by norm_num, one] at e
  have := root (-1)
  rw [show f (-1) ^ 4 = f (-1) * f (-1) * (f (-1) * f (-1)) by ring, ← e] at this; norm_num at this

theorem continuous : ¬ Unary.Continuous (fun a => a ^ (1 / 4 : ℂ) : ℂ → ℂ) :=
  fourth_root_jumps (f := f) root one

theorem has_unique_fixed_point : ¬ Unary.HasUniqueFixedPoint (fun a => a ^ (1 / 4 : ℂ) : ℂ → ℂ) :=
  Twice.two 0 1 (zero) (one) (zero_ne_one)

theorem eventually_periodic : ¬ Unary.EventuallyPeriodic (fun a => a ^ (1 / 4 : ℂ) : ℂ → ℂ) :=
  by have := Orbits.complex_roots (n := 4) (by norm_num); push_cast at this; exact this

theorem exponential : ¬ Unary.Exponential (fun a => a ^ (1 / 4 : ℂ) : ℂ → ℂ) :=
  SumsProducts.not_exponential zero 1 (one.trans_ne one_ne_zero)

theorem vertically_asymptotic : ¬ Unary.VerticallyAsymptotic (fun a => a ^ (1 / 4 : ℂ) : ℂ → ℂ) :=
  FarAway.locally_bounded_total (FarAway.croot_bounded (k := 4) (by norm_num))

theorem horizontally_asymptotic : ¬ Unary.HorizontallyAsymptotic (fun a => a ^ (1 / 4 : ℂ) : ℂ → ℂ) :=
  FarAway.total_h (FarAway.not_horizontal_complex (FarAway.flees_on FarAway.self (fun n => n ^ 4) (fun n => n) (FarAway.away fun n => by rw [norm_pow, Complex.norm_natCast]; exact_mod_cast FarAway.power_up n (k := 4) (by norm_num)) (fun n => FarAway.croot n (k := 4) (by norm_num)) fun n => by rw [Complex.norm_natCast]))

theorem obliquely_asymptotic : ¬ Unary.ObliquelyAsymptotic (fun a => a ^ (1 / 4 : ℂ) : ℂ → ℂ) :=
  FarAway.total_o (FarAway.not_oblique_complex (FarAway.slow_on FarAway.self FarAway.complex_far (fun n => n ^ 4) (fun n => n) (FarAway.away fun n => by rw [norm_pow, Complex.norm_natCast]; exact_mod_cast FarAway.power_up n (k := 4) (by norm_num)) (fun n => FarAway.croot n (k := 4) (by norm_num)) fun n => by
    rw [norm_pow, Complex.norm_natCast]; exact_mod_cast FarAway.power_big n (k := 4) (by norm_num)))

end unary.complex.fourth_root
