import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Odbas.Analysis
import Odbas.ComplexOrbits
import Odbas.Hyperbolic
import Odbas.RealAsymptotes
import Odbas.Slopes

/-! (ℝ, cosh) -/

namespace unary.real.cosh
open Odbas Odbas.Climbing Odbas.Hyperbolic

private theorem up : Real.cosh 0 < Real.cosh 1 := Real.cosh_zero ▸ one_lt_cosh_one
private theorem down : Real.cosh 0 < Real.cosh (-1) := by rw [Real.cosh_neg]; exact up

theorem well_defined : Unary.WellDefined Real.cosh := fun _ _ h => by rw [h]

theorem closed : Unary.Closed Real.cosh := fun _ => ⟨_, rfl⟩

theorem anti_identity : Unary.AntiIdentity Real.cosh := Climbing.antiIdentity self_lt_cosh

theorem identity : ¬ Unary.Identity Real.cosh := fun h => (self_lt_cosh 0).ne (h 0).symm

theorem has_fixed_point : ¬ Unary.HasFixedPoint Real.cosh :=
  fun ⟨x, h⟩ => (self_lt_cosh x).ne h.symm

theorem potent : ¬ Unary.Potent Real.cosh := above_not_potent self_lt_cosh 0

theorem constant : ¬ Unary.Constant Real.cosh := fun h => up.ne (h 0 1)

theorem involutive : ¬ Unary.Involutive Real.cosh := fun h => (Real.cosh_pos _).ne' (h 0)

theorem idempotent : ¬ Unary.Idempotent Real.cosh := fun h => (self_lt_cosh _).ne' (h 0)

theorem unipotent : ¬ Unary.Unipotent Real.cosh := fun h => by
  have := h 0 1; rw [Real.cosh_zero] at this
  exact (Real.cosh_lt_cosh.mpr (by rw [abs_one, abs_of_pos (Real.cosh_pos 1)]; exact one_lt_cosh_one)).ne this

theorem injective : ¬ Unary.Injective Real.cosh :=
  fun h => h 1 (-1) (by norm_num) (Real.cosh_neg 1).symm

theorem surjective : ¬ Unary.Surjective Real.cosh :=
  fun h => by obtain ⟨x, h⟩ := h 0; exact (Real.cosh_pos x).ne' h

theorem increasing : ¬ Unary.Increasing Real.cosh := fun h => down.not_ge (h (-1) 0 (by norm_num))

theorem strictly_increasing : ¬ Unary.StrictlyIncreasing Real.cosh :=
  fun h => down.not_gt (h (-1) 0 (by norm_num))

theorem decreasing : ¬ Unary.Decreasing Real.cosh := fun h => up.not_ge (h 0 1 (by norm_num))

theorem strictly_decreasing : ¬ Unary.StrictlyDecreasing Real.cosh :=
  fun h => up.not_gt (h 0 1 (by norm_num))

theorem even : Unary.Even Real.cosh := Real.cosh_neg

theorem odd : ¬ Unary.Odd Real.cosh :=
  fun h => by have := h 0; rw [neg_zero, Real.cosh_zero] at this; norm_num at this

theorem periodic : ¬ Unary.Periodic Real.cosh := fun ⟨p, n, h⟩ => by
  have := h 0; rw [zero_add, Real.cosh_zero] at this; exact (Real.one_lt_cosh.mpr n).ne' this

theorem additive : ¬ Unary.Additive Real.cosh :=
  fun h => by have := h 0 0; rw [add_zero, Real.cosh_zero] at this; norm_num at this

theorem subadditive : ¬ Unary.Subadditive Real.cosh := fun h => by
  -- cosh(2 a) = 2 cosh²(a) − 1, for the a where cosh(a) = 2
  have := h (Real.arcosh 2) (Real.arcosh 2)
  rw [← two_mul, Real.cosh_two_mul, Real.sinh_sq, Real.cosh_arcosh (by norm_num)] at this; norm_num at this

theorem multiplicative : ¬ Unary.Multiplicative Real.cosh := fun h => by
  have := h 1 0; rw [mul_zero, Real.cosh_zero, mul_one] at this; exact one_lt_cosh_one.ne this

theorem convex : Unary.Convex Real.cosh := fun a b t ⟨h, g⟩ => by
  have c := convexOn_exp.2
  have g : 0 ≤ 1 - t := sub_nonneg.mpr g
  have u := c (Set.mem_univ a) (Set.mem_univ b) h g (by ring)
  have v := c (Set.mem_univ (-a)) (Set.mem_univ (-b)) h g (by ring)
  simp only [smul_eq_mul] at u v
  rw [show t * -a + (1 - t) * -b = -(t * a + (1 - t) * b) by ring] at v
  rw [Real.cosh_eq, Real.cosh_eq, Real.cosh_eq]; linarith

theorem analytic : Unary.Analytic Real.cosh :=
  fun _ => (Real.contDiff_cosh (n := ⊤)).contDiffAt.analyticAt

theorem eventually_periodic : ¬ Unary.EventuallyPeriodic Real.cosh :=
  Orbits.real_cosh

theorem exponential : ¬ Unary.Exponential Real.cosh :=
  fun h => by
    have := h 1 (-1); rw [add_neg_cancel, Real.cosh_zero, Real.cosh_neg] at this
    nlinarith [Real.one_lt_cosh.mpr (one_ne_zero (α := ℝ))]

theorem extensive : Unary.Extensive Real.cosh :=
  fun a => by
  have := Real.cosh_eq a; have := Real.add_one_le_exp a; have := Real.add_one_le_exp (-a)
  rcases le_total a 1 with l | l
  · exact l.trans (Real.one_le_cosh a)
  · have := Real.quadratic_le_exp_of_nonneg (show 0 ≤ a by linarith)
    rw [Real.cosh_eq]; nlinarith [Real.exp_pos (-a), sq_nonneg (a - 1)]

theorem superadditive : ¬ Unary.Superadditive Real.cosh :=
  fun h => by
  have := h 0 0
  rw [add_zero, Real.cosh_zero] at this; norm_num at this

theorem uniformly_continuous : ¬ Unary.UniformlyContinuous Real.cosh :=
  Slopes.cosh

theorem vertically_asymptotic : ¬ Unary.VerticallyAsymptotic Real.cosh :=
  FarAway.continuous Real.continuous_cosh

theorem horizontally_asymptotic : ¬ Unary.HorizontallyAsymptotic Real.cosh :=
  FarAway.total_h (FarAway.not_horizontal_real
    (FarAway.flees_up (fun n => 4 * n) (fun n => Real.cosh (4 * n)) FarAway.four (fun n => rfl) FarAway.cosh_up)
    (FarAway.flees_down (fun n => -(4 * n)) (fun n => Real.cosh (4 * n)) (fun n => neg_le_neg (FarAway.four n)) (fun n => Real.cosh_neg _) fun n => by
      rw [abs_of_nonneg (n.cast_nonneg.trans (FarAway.cosh_up n))]; exact FarAway.cosh_up n))

theorem obliquely_asymptotic : ¬ Unary.ObliquelyAsymptotic Real.cosh :=
  FarAway.total_o (FarAway.not_oblique_real
    (FarAway.fast_up (fun n => 4 * n) (fun n => Real.cosh (4 * n)) FarAway.four (fun n => rfl) FarAway.cosh_big)
    (FarAway.fast_down (fun n => -(4 * n)) (fun n => Real.cosh (4 * n)) (fun n => neg_le_neg (FarAway.four n)) (fun n => Real.cosh_neg _) fun n => by
      rw [abs_of_nonneg (n.cast_nonneg.trans (FarAway.cosh_up n))]; rw [abs_neg, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 4 * n)]; exact FarAway.cosh_big n))

end unary.real.cosh
