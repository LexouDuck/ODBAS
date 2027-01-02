import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Odbas.Analysis
import Odbas.FixedPoints
import Odbas.Hyperbolic
import Odbas.RealAsymptotes
import Odbas.Slopes
import Odbas.Steepness
import Odbas.SumsProducts
import Odbas.Twice

/-! (ℝ, tanh) -/

namespace unary.real.tanh
open Odbas Odbas.Climbing Odbas.Hyperbolic

theorem well_defined : Unary.WellDefined Real.tanh := fun _ _ h => by rw [h]

theorem closed : Unary.Closed Real.tanh := fun _ => ⟨_, rfl⟩

theorem identity : ¬ Unary.Identity Real.tanh := fun h => (tanh_ne one_ne_zero) (h 1)

theorem involutive : ¬ Unary.Involutive Real.tanh :=
  not_involutive tanh_strictMono (tanh_ne one_ne_zero)

theorem idempotent : ¬ Unary.Idempotent Real.tanh :=
  not_idempotent tanh_strictMono (tanh_ne one_ne_zero)

theorem potent : ¬ Unary.Potent Real.tanh := not_potent tanh_strictMono (tanh_ne one_ne_zero)

theorem constant : ¬ Unary.Constant Real.tanh := not_constant tanh_strictMono zero_lt_one

theorem unipotent : ¬ Unary.Unipotent Real.tanh := not_unipotent tanh_strictMono zero_lt_one

theorem injective : Unary.Injective Real.tanh := Climbing.injective tanh_strictMono

theorem increasing : Unary.Increasing Real.tanh := Climbing.increasing tanh_strictMono

theorem strictly_increasing : Unary.StrictlyIncreasing Real.tanh :=
  Climbing.strictlyIncreasing tanh_strictMono

theorem decreasing : ¬ Unary.Decreasing Real.tanh := not_decreasing tanh_strictMono zero_lt_one

theorem strictly_decreasing : ¬ Unary.StrictlyDecreasing Real.tanh :=
  not_strictlyDecreasing tanh_strictMono zero_lt_one

theorem periodic : ¬ Unary.Periodic Real.tanh := not_periodic tanh_strictMono

theorem even : ¬ Unary.Even Real.tanh := not_even tanh_strictMono

theorem has_fixed_point : Unary.HasFixedPoint Real.tanh := ⟨0, Real.tanh_zero⟩

theorem anti_identity : ¬ Unary.AntiIdentity Real.tanh := fun h => h 0 Real.tanh_zero

theorem surjective : ¬ Unary.Surjective Real.tanh :=
  fun h => by obtain ⟨x, h⟩ := h 1; exact (tanh_range x).2.ne h

theorem odd : Unary.Odd Real.tanh := Real.tanh_neg

theorem additive : ¬ Unary.Additive Real.tanh := fun h => by
  have := h 1 1; rw [one_add_one_eq_two] at this; linarith [tanh_two]

theorem subadditive : ¬ Unary.Subadditive Real.tanh := fun h => by
  have := h (-1) (-1); rw [show (-1 : ℝ) + -1 = -2 by norm_num, Real.tanh_neg, Real.tanh_neg] at this
  linarith [tanh_two]

theorem multiplicative : ¬ Unary.Multiplicative Real.tanh := fun h => by
  have := h 1 1; rw [mul_one] at this; nlinarith [tanh_pos, (tanh_range 1).2]

theorem convex : ¬ Unary.Convex Real.tanh := fun h => by
  have := h 0 2 (1 / 2) (by norm_num)
  rw [show 1 / 2 * (0 : ℝ) + (1 - 1 / 2) * 2 = 1 by norm_num, Real.tanh_zero] at this; linarith [tanh_two]

theorem analytic : Unary.Analytic Real.tanh :=
  fun _ => (tanh_contDiff (n := ⊤)).contDiffAt.analyticAt

theorem has_unique_fixed_point : Unary.HasUniqueFixedPoint Real.tanh :=
  ⟨0, Real.tanh_zero, fun _ h => FixedPoints.tanh_eq h⟩

theorem exponential : ¬ Unary.Exponential Real.tanh :=
  SumsProducts.not_exponential Real.tanh_zero 1 Hyperbolic.tanh_pos.ne'

theorem bounded : Unary.Bounded Real.tanh :=
  ⟨-1, 1, fun a => ⟨(Real.neg_one_lt_tanh a).le, (Real.tanh_lt_one a).le⟩⟩

theorem isometry : ¬ Unary.Isometry Real.tanh :=
  Steepness.not_isometry 2 0 (by
    have a := Real.tanh_lt_one 2
    have b := Real.neg_one_lt_tanh 2
    rw [Real.tanh_zero, Real.dist_eq, Real.dist_eq, sub_zero]
    have := abs_lt.mpr ⟨b, a⟩
    norm_num; intro; linarith)

theorem lipschitz : Unary.Lipschitz Real.tanh :=
  Slopes.tanh

theorem vertically_asymptotic : ¬ Unary.VerticallyAsymptotic Real.tanh :=
  FarAway.bounded 0 1 fun a => by
  rw [Real.dist_eq, sub_zero]; exact (Real.abs_tanh_lt_one a).le

theorem obliquely_asymptotic : ¬ Unary.ObliquelyAsymptotic Real.tanh :=
  FarAway.total_o (FarAway.bounded_real (1) fun a x e => by
  rw [← (show Real.tanh a = x from e)]; exact (Real.abs_tanh_lt_one a).le)

theorem horizontally_asymptotic : Unary.HorizontallyAsymptotic Real.tanh :=
  FarAway.levels_off tanh_strictMono.monotone 1 fun a => (Real.tanh_lt_one a).le

end unary.real.tanh
