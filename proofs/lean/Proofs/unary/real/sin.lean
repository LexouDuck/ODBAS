import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Odbas.Analysis
import Odbas.ComplexOrbits
import Odbas.FixedPoints
import Odbas.RealAsymptotes
import Odbas.Slopes
import Odbas.SumsProducts
import Odbas.Twice

/-! (ℝ, sin) -/

namespace unary.real.sin
open Odbas

theorem closed : Odbas.Unary.Closed Real.sin := fun _ => ⟨_, rfl⟩

theorem has_fixed_point : Odbas.Unary.HasFixedPoint Real.sin := ⟨0, Real.sin_zero⟩

theorem identity : ¬ Odbas.Unary.Identity Real.sin :=
  fun h => by have := h Real.pi; rw [Real.sin_pi] at this; exact Real.pi_ne_zero this.symm

theorem constant : ¬ Odbas.Unary.Constant Real.sin :=
  fun h => by have := h 0 (Real.pi / 2); simp at this

theorem idempotent : ¬ Odbas.Unary.Idempotent Real.sin := fun h => by
  have := h (Real.pi / 2); rw [Real.sin_pi_div_two] at this; exact (Real.sin_lt one_pos).ne this

theorem unipotent : ¬ Odbas.Unary.Unipotent Real.sin := fun h => by
  have := h (Real.pi / 2) 0; rw [Real.sin_pi_div_two, Real.sin_zero, Real.sin_zero] at this
  exact (Real.sin_pos_of_pos_of_le_one one_pos le_rfl).ne' this

theorem potent : ¬ Odbas.Unary.Potent Real.sin := fun h => by
  -- from π/2: 1, sin(1), sin(sin(1))… goes down, and stays above 0
  have low : ∀ n, 0 < Unary.power Real.sin (Real.pi / 2) (n + 1) ∧
      Unary.power Real.sin (Real.pi / 2) (n + 1) ≤ 1 := fun n => by
    induction n with
    | zero => exact ⟨by simp [Unary.power], Real.sin_le_one _⟩
    | succ n ih => exact ⟨Real.sin_pos_of_pos_of_le_one ih.1 ih.2, Real.sin_le_one _⟩
  obtain ⟨n, hn⟩ := h (Real.pi / 2)
  rw [Real.sin_pi_div_two] at hn
  exact ((Real.sin_lt (low n).1).trans_le (low n).2).ne hn

theorem well_defined : Odbas.Unary.WellDefined Real.sin := fun _ _ h => by rw [h]

theorem injective : ¬ Odbas.Unary.Injective Real.sin :=
  fun h => h 0 Real.pi Real.pi_ne_zero.symm (by simp)

theorem surjective : ¬ Odbas.Unary.Surjective Real.sin := fun h => by
  obtain ⟨x, hx⟩ := h 2; linarith [Real.sin_le_one x]

theorem increasing : ¬ Odbas.Unary.Increasing Real.sin := fun h => by
  have := h (Real.pi / 2) Real.pi (by linarith [Real.pi_pos]); norm_num at this

theorem decreasing : ¬ Odbas.Unary.Decreasing Real.sin := fun h => by
  have := h 0 (Real.pi / 2) (by linarith [Real.pi_pos]); norm_num at this

theorem even : ¬ Odbas.Unary.Even Real.sin :=
  fun h => by have := h (Real.pi / 2); norm_num [Real.sin_neg] at this

theorem odd : Odbas.Unary.Odd Real.sin := Real.sin_neg

theorem periodic : Odbas.Unary.Periodic Real.sin :=
  ⟨2 * Real.pi, by simp [Real.pi_ne_zero], Real.sin_add_two_pi⟩

theorem additive : ¬ Odbas.Unary.Additive Real.sin := fun h => by
  have := h (Real.pi / 2) (Real.pi / 2); rw [add_halves] at this; norm_num at this

theorem multiplicative : ¬ Odbas.Unary.Multiplicative Real.sin := fun h => by
  have := h (Real.pi / 2) 1; rw [mul_one, Real.sin_pi_div_two, one_mul] at this
  exact (Real.sin_lt one_pos).ne this.symm

theorem convex : ¬ Odbas.Unary.Convex Real.sin := fun h => by
  have := h 0 Real.pi (1 / 2) (by norm_num)
  rw [show 1 / 2 * 0 + (1 - 1 / 2) * Real.pi = Real.pi / 2 by ring] at this; norm_num at this

theorem analytic : Odbas.Unary.Analytic Real.sin := fun _ => Real.analyticAt_sin

theorem has_unique_fixed_point : Unary.HasUniqueFixedPoint Real.sin :=
  ⟨0, Real.sin_zero, fun _ h => FixedPoints.sin_eq h⟩

theorem eventually_periodic : ¬ Unary.EventuallyPeriodic Real.sin :=
  Orbits.real_sin

theorem exponential : ¬ Unary.Exponential Real.sin :=
  SumsProducts.not_exponential Real.sin_zero (Real.pi / 2) (by simp)

theorem bounded : Unary.Bounded Real.sin :=
  ⟨-1, 1, fun a => ⟨Real.neg_one_le_sin a, Real.sin_le_one a⟩⟩

theorem lipschitz : Unary.Lipschitz Real.sin :=
  Slopes.sin

theorem vertically_asymptotic : ¬ Unary.VerticallyAsymptotic Real.sin :=
  FarAway.continuous Real.continuous_sin

theorem horizontally_asymptotic : ¬ Unary.HorizontallyAsymptotic Real.sin :=
  FarAway.total_h (FarAway.periodic_real (p := 2 * Real.pi) Real.two_pi_pos (fun a x => by simp only [PartialUnary.graph, Real.sin_add_two_pi])
    (Real.sin_zero)
    (Real.sin_pi_div_two) (by norm_num))

theorem obliquely_asymptotic : ¬ Unary.ObliquelyAsymptotic Real.sin :=
  FarAway.total_o (FarAway.periodic_real_slant (p := 2 * Real.pi) Real.two_pi_pos (fun a x => by simp only [PartialUnary.graph, Real.sin_add_two_pi])
    (Real.sin_zero))

end unary.real.sin
