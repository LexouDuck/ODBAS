import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Odbas.Analysis
import Odbas.RealAsymptotes
import Odbas.Slopes
import Odbas.Steepness

/-! (ℝ, exp) -/

namespace unary.real.exp
open Odbas

theorem closed : Odbas.Unary.Closed Real.exp := fun _ => ⟨_, rfl⟩

theorem anti_identity : Odbas.Unary.AntiIdentity Real.exp :=
  fun a => ((lt_add_one a).trans_le (Real.add_one_le_exp a)).ne'

theorem unipotent : ¬ Odbas.Unary.Unipotent Real.exp := fun h => by
  have := Real.exp_injective (Real.exp_injective (h 0 1)); norm_num at this

theorem potent : ¬ Odbas.Unary.Potent Real.exp := fun h => by
  -- from 0: 1, e, e^e… is never 1 again
  have up : ∀ n, 0 ≤ Unary.power Real.exp 0 n := fun n => by
    cases n with
    | zero => exact le_rfl
    | succ n => exact (Real.exp_pos _).le
  obtain ⟨n, hn⟩ := h 0
  have h1 : Real.exp (Unary.power Real.exp 0 (n + 1)) = Real.exp 0 := hn
  have h2 : (1 : ℝ) ≤ Unary.power Real.exp 0 (n + 1) := Real.one_le_exp (up n)
  linarith [Real.exp_injective h1]

theorem well_defined : Odbas.Unary.WellDefined Real.exp := fun _ _ h => by rw [h]

theorem surjective : ¬ Odbas.Unary.Surjective Real.exp := fun h => by
  obtain ⟨x, hx⟩ := h 0; exact (Real.exp_pos x).ne' hx

theorem increasing : Odbas.Unary.Increasing Real.exp := fun _ _ => Real.exp_le_exp.mpr

theorem strictly_increasing : Odbas.Unary.StrictlyIncreasing Real.exp :=
  fun _ _ => Real.exp_lt_exp.mpr

theorem decreasing : ¬ Odbas.Unary.Decreasing Real.exp :=
  fun h => by have := Real.exp_le_exp.mp (h 0 1 zero_le_one); linarith

theorem multiplicative : ¬ Odbas.Unary.Multiplicative Real.exp := fun h => by
  have := h 1 0; simp at this; exact (Real.one_lt_exp_iff.mpr one_pos).ne this

theorem subadditive : ¬ Odbas.Unary.Subadditive Real.exp := fun h => by
  have h := h 1 1
  rw [Real.exp_add] at h
  nlinarith [Real.exp_one_gt_d9]

theorem convex : Odbas.Unary.Convex Real.exp := fun a b t ⟨h, g⟩ => by
  simpa using convexOn_exp.2 (Set.mem_univ a) (Set.mem_univ b) h (sub_nonneg.mpr g) (by ring)

theorem analytic : Odbas.Unary.Analytic Real.exp := fun _ => analyticAt_rexp

theorem strictly_decreasing : ¬ Unary.StrictlyDecreasing Real.exp :=
  fun h => by have := Real.exp_lt_exp.mp (h 0 1 one_pos); linarith

theorem exponential : Unary.Exponential Real.exp :=
  Real.exp_add

theorem extensive : Unary.Extensive Real.exp :=
  fun a => by linarith [Real.add_one_le_exp a]

theorem superadditive : ¬ Unary.Superadditive Real.exp :=
  fun h => by
  have := h 0 0
  rw [add_zero, Real.exp_zero] at this; norm_num at this

theorem concave : ¬ Unary.Concave Real.exp :=
  fun h => by
  have h := h 0 2 (1 / 2) ⟨by norm_num, by norm_num⟩
  rw [show (1 / 2 * 0 + (1 - 1 / 2) * 2 : ℝ) = 1 by norm_num, show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add, Real.exp_zero] at h
  have := Real.add_one_le_exp 1
  nlinarith

theorem isometry : ¬ Unary.Isometry Real.exp :=
  Steepness.not_isometry 2 0 (by
    have := Real.add_one_lt_exp (show (2 : ℝ) ≠ 0 by norm_num)
    rw [Real.exp_zero, Real.dist_eq, Real.dist_eq, abs_of_pos (by linarith)]; norm_num; intro; linarith)

theorem uniformly_continuous : ¬ Unary.UniformlyContinuous Real.exp :=
  Slopes.exp

theorem vertically_asymptotic : ¬ Unary.VerticallyAsymptotic Real.exp :=
  FarAway.continuous Real.continuous_exp

theorem horizontally_asymptotic : Unary.HorizontallyAsymptotic Real.exp :=
  FarAway.horizontal_left Real.tendsto_exp_atBot

theorem obliquely_asymptotic : ¬ Unary.ObliquelyAsymptotic Real.exp :=
  FarAway.total_o (FarAway.not_oblique_real
    (FarAway.fast_up (fun n => 2 * n) (fun n => Real.exp (2 * n)) FarAway.twice (fun n => rfl) FarAway.exp_big)
    (FarAway.slow_down (fun n => -n) (fun n => Real.exp (-n)) (fun n => le_rfl) (fun n => rfl) fun n => by
      rw [abs_neg, Nat.abs_cast, Real.abs_exp]
      exact mul_le_of_le_one_right n.cast_nonneg (Real.exp_le_one_iff.mpr (by linarith [n.cast_nonneg (α := ℝ)]))))

end unary.real.exp
