import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum
import Odbas.Analysis
import Odbas.ComplexAsymptotes
import Odbas.ComplexOrbits
import Odbas.ComplexRoots
import Odbas.FarAway
import Odbas.SumsProducts
import Odbas.Twice

/-! (ℂ, ²√…) -/

namespace unary.complex.sqrt
open Odbas Odbas.ComplexRoots Complex

private noncomputable def f (a : ℂ) : ℂ := a ^ (1 / 2 : ℂ)
private theorem root (a : ℂ) : f a ^ 2 = a := by
  have := root_pow (n := 2) (by decide) a; push_cast at this; exact this
private theorem real {r : ℝ} (h : 0 ≤ r) : f (r ^ 2 : ℝ) = r := by
  have := root_real (n := 2) (by decide) h; push_cast at this; rw [f]; push_cast; exact this
private theorem zero : f 0 = 0 := by have := real le_rfl; norm_num at this; exact this
private theorem one : f 1 = 1 := one_cpow _
private theorem four : f 4 = 2 := by
  have := real zero_le_two; push_cast at this; rwa [show (2 : ℂ) ^ 2 = 4 by norm_num] at this
private theorem injective' {a b : ℂ} (h : f a = f b) : a = b := by
  rw [← root a, h, root]
/-- (−1) ^ (1/2) is a turn of 90°. -/
private theorem minus : f (-1) ≠ -1 := fun h => by
  have := root (-1); rw [h] at this; norm_num at this

theorem well_defined : Unary.WellDefined (fun a => a ^ (1 / 2 : ℂ) : ℂ → ℂ) :=
  fun _ _ h => by rw [h]

theorem closed : Unary.Closed (fun a => a ^ (1 / 2 : ℂ) : ℂ → ℂ) := fun _ => ⟨_, rfl⟩

theorem has_fixed_point : Unary.HasFixedPoint (fun a => a ^ (1 / 2 : ℂ) : ℂ → ℂ) := ⟨1, one⟩

theorem identity : ¬ Unary.Identity (fun a => a ^ (1 / 2 : ℂ) : ℂ → ℂ) :=
  fun h => by have := four.symm.trans (h 4); norm_num at this

theorem constant : ¬ Unary.Constant (fun a => a ^ (1 / 2 : ℂ) : ℂ → ℂ) :=
  fun h => zero_ne_one (zero.symm.trans ((h 0 1).trans one))

theorem involutive : ¬ Unary.Involutive (fun a => a ^ (1 / 2 : ℂ) : ℂ → ℂ) := fun h => by
  have e : f (f 4) = 4 := h 4
  have := root (f 4); rw [e, four] at this; norm_num at this

theorem idempotent : ¬ Unary.Idempotent (fun a => a ^ (1 / 2 : ℂ) : ℂ → ℂ) := fun h => by
  have e : f (f 4) = f 4 := h 4
  have := root 2; rw [four] at e; rw [e] at this; norm_num at this

theorem unipotent : ¬ Unary.Unipotent (fun a => a ^ (1 / 2 : ℂ) : ℂ → ℂ) :=
  fun h => zero_ne_one (α := ℂ) <| by
  have e : f (f 0) = f (f 1) := h 0 1
  rwa [zero, zero, one, one] at e

theorem potent : ¬ Unary.Potent (fun a => a ^ (1 / 2 : ℂ) : ℂ → ℂ) := fun h => by
  -- from 4 to 2, and then between 1 and 2
  have step {r : ℝ} (h : 1 < r ∧ r ≤ 2) : ∃ s : ℝ, (1 < s ∧ s < 2) ∧ f r = s := by
    have r0 : 0 ≤ r := by linarith
    have e : (r ^ (1 / 2 : ℝ)) ^ 2 = r := by
      have := Real.rpow_inv_natCast_pow r0 (n := 2) (by decide)
      push_cast at this; rwa [one_div]
    have s1 : 1 < r ^ (1 / 2 : ℝ) := Real.one_lt_rpow h.1 (by norm_num)
    refine ⟨r ^ (1 / 2 : ℝ), ⟨s1, ?_⟩, ?_⟩
    · by_contra k
      have := pow_le_pow_left₀ zero_le_two (not_lt.mp k) 2; norm_num [e] at this; linarith
    · have := real (r := r ^ (1 / 2 : ℝ)) (by linarith); rwa [e] at this
  have low : ∀ n, ∃ r : ℝ, (1 < r ∧ r < 2) ∧ Unary.power f 4 (n + 2) = r := fun n => by
    induction n with
    | zero =>
      obtain ⟨s, l, e⟩ := step (r := 2) (by norm_num)
      refine ⟨s, l, ?_⟩
      show f (f 4) = (s : ℂ); rw [four]; exact_mod_cast e
    | succ n ih =>
      obtain ⟨r, l, e⟩ := ih
      obtain ⟨s, m, k⟩ := step ⟨l.1, l.2.le⟩
      exact ⟨s, m, (congrArg f e).trans k⟩
  obtain ⟨n, h⟩ := h 4
  obtain ⟨r, l, e⟩ := low n
  have : r = 2 := by exact_mod_cast e.symm.trans (h.trans four)
  exact l.2.ne this

theorem injective : Unary.Injective (fun a => a ^ (1 / 2 : ℂ) : ℂ → ℂ) :=
  fun _ _ n h => n (injective' h)

theorem surjective : ¬ Unary.Surjective (fun a => a ^ (1 / 2 : ℂ) : ℂ → ℂ) := fun h => by
  -- only 1 could give −1
  obtain ⟨x, h⟩ := h (-1)
  have e := root x; rw [show f x = -1 from h] at e
  have : x = 1 := by rw [← e]; norm_num
  rw [this] at h; have := one.symm.trans h; norm_num at this

theorem even : ¬ Unary.Even (fun a => a ^ (1 / 2 : ℂ) : ℂ → ℂ) :=
  fun h => by have := injective' (h 1); norm_num at this

theorem odd : ¬ Unary.Odd (fun a => a ^ (1 / 2 : ℂ) : ℂ → ℂ) :=
  fun h => minus ((h 1).trans (congrArg Neg.neg one))

theorem periodic : ¬ Unary.Periodic (fun a => a ^ (1 / 2 : ℂ) : ℂ → ℂ) :=
  fun ⟨p, n, h⟩ => n (by have := injective' (h 0); rwa [zero_add] at this)

theorem additive : ¬ Unary.Additive (fun a => a ^ (1 / 2 : ℂ) : ℂ → ℂ) := fun h => by
  have e : f (1 + 1) = f 1 + f 1 := h 1 1
  have := root (1 + 1); rw [e, one] at this; norm_num at this

theorem multiplicative : ¬ Unary.Multiplicative (fun a => a ^ (1 / 2 : ℂ) : ℂ → ℂ) := fun h => by
  -- √−1 × √−1 = −1, and √1 = 1
  have e : f (-1 * -1) = f (-1) * f (-1) := h (-1) (-1)
  rw [show (-1 * -1 : ℂ) = 1 by norm_num, one, ← pow_two, root] at e; norm_num at e

theorem continuous : ¬ Unary.Continuous (fun a => a ^ (1 / 2 : ℂ) : ℂ → ℂ) :=
  root_jumps (f := f) (.inl rfl) root one

theorem has_unique_fixed_point : ¬ Unary.HasUniqueFixedPoint (fun a => a ^ (1 / 2 : ℂ) : ℂ → ℂ) :=
  Twice.two 0 1 (zero) (one) (zero_ne_one)

theorem eventually_periodic : ¬ Unary.EventuallyPeriodic (fun a => a ^ (1 / 2 : ℂ) : ℂ → ℂ) :=
  by have := Orbits.complex_roots (n := 2) (by norm_num); push_cast at this; exact this

theorem exponential : ¬ Unary.Exponential (fun a => a ^ (1 / 2 : ℂ) : ℂ → ℂ) :=
  SumsProducts.not_exponential zero 1 (one.trans_ne one_ne_zero)

theorem vertically_asymptotic : ¬ Unary.VerticallyAsymptotic (fun a => a ^ (1 / 2 : ℂ) : ℂ → ℂ) :=
  FarAway.locally_bounded_total (FarAway.croot_bounded (k := 2) (by norm_num))

theorem horizontally_asymptotic : ¬ Unary.HorizontallyAsymptotic (fun a => a ^ (1 / 2 : ℂ) : ℂ → ℂ) :=
  FarAway.total_h (FarAway.not_horizontal_complex (FarAway.flees_on FarAway.self (fun n => n ^ 2) (fun n => n) (FarAway.away fun n => by rw [norm_pow, Complex.norm_natCast]; exact_mod_cast FarAway.power_up n (k := 2) (by norm_num)) (fun n => FarAway.croot n (k := 2) (by norm_num)) fun n => by rw [Complex.norm_natCast]))

theorem obliquely_asymptotic : ¬ Unary.ObliquelyAsymptotic (fun a => a ^ (1 / 2 : ℂ) : ℂ → ℂ) :=
  FarAway.total_o (FarAway.not_oblique_complex (FarAway.slow_on FarAway.self FarAway.complex_far (fun n => n ^ 2) (fun n => n) (FarAway.away fun n => by rw [norm_pow, Complex.norm_natCast]; exact_mod_cast FarAway.power_up n (k := 2) (by norm_num)) (fun n => FarAway.croot n (k := 2) (by norm_num)) fun n => by
    rw [norm_pow, Complex.norm_natCast]; exact_mod_cast FarAway.power_big n (k := 2) (by norm_num)))

end unary.complex.sqrt
