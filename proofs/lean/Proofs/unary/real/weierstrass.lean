import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Odbas.Analysis
import Odbas.RealAsymptotes
import Odbas.Slopes
import Odbas.SumsProducts
import Odbas.Twice
import Odbas.Weierstrass

/-! (ℝ, W) -/

namespace unary.real.weierstrass
open Odbas Odbas.Weierstrass

theorem well_defined : Unary.WellDefined Odbas.weierstrass := fun _ _ h => by rw [h]

theorem closed : Unary.Closed Odbas.weierstrass := fun _ => ⟨_, rfl⟩

theorem has_fixed_point : Unary.HasFixedPoint Odbas.weierstrass := ⟨2, two⟩

theorem anti_identity : ¬ Unary.AntiIdentity Odbas.weierstrass := fun h => h 2 two

theorem identity : ¬ Unary.Identity Odbas.weierstrass :=
  fun h => by have := h 0; rw [zero] at this; norm_num at this

theorem involutive : ¬ Unary.Involutive Odbas.weierstrass :=
  fun h => by have := h 0; rw [zero, two] at this; norm_num at this

theorem constant : ¬ Unary.Constant Odbas.weierstrass :=
  fun h => by have := h 0 1; rw [zero, one] at this; norm_num at this

theorem idempotent : ¬ Unary.Idempotent Odbas.weierstrass :=
  fun h => by have := h 1; rw [one, neg_two] at this; norm_num at this

theorem unipotent : ¬ Unary.Unipotent Odbas.weierstrass := fun h => by
  obtain ⟨x, e⟩ := reaches_one
  have := h 0 x; rw [zero, two, e, one] at this; norm_num at this

theorem potent : ¬ Unary.Potent Odbas.weierstrass := fun h => by
  -- the values of 1 are −2, 2, 2, 2…
  have : ∀ n, Unary.power weierstrass 1 (n + 2) = 2 := fun n => by
    induction n with
    | zero => show weierstrass (weierstrass 1) = 2; rw [one, neg_two]
    | succ n ih => exact (congrArg weierstrass ih).trans two
  obtain ⟨n, h⟩ := h 1
  rw [this, one] at h; norm_num at h

theorem injective : ¬ Unary.Injective Odbas.weierstrass :=
  fun h => h 0 2 (by norm_num) (zero.trans two.symm)

theorem surjective : ¬ Unary.Surjective Odbas.weierstrass :=
  fun h => by obtain ⟨x, h⟩ := h 3; have := range x; rw [h] at this; norm_num at this

theorem increasing : ¬ Unary.Increasing Odbas.weierstrass :=
  fun h => by have := h 0 1 zero_le_one; rw [zero, one] at this; norm_num at this

theorem strictly_increasing : ¬ Unary.StrictlyIncreasing Odbas.weierstrass :=
  fun h => by have := h 0 1 zero_lt_one; rw [zero, one] at this; norm_num at this

theorem decreasing : ¬ Unary.Decreasing Odbas.weierstrass :=
  fun h => by have := h 1 2 one_le_two; rw [one, two] at this; norm_num at this

theorem strictly_decreasing : ¬ Unary.StrictlyDecreasing Odbas.weierstrass :=
  fun h => by have := h 1 2 one_lt_two; rw [one, two] at this; norm_num at this

theorem even : Unary.Even Odbas.weierstrass := Weierstrass.even

theorem odd : ¬ Unary.Odd Odbas.weierstrass :=
  fun h => by have := h 0; rw [neg_zero, zero] at this; norm_num at this

theorem periodic : Unary.Periodic Odbas.weierstrass := ⟨2, two_ne_zero, turn⟩

theorem additive : ¬ Unary.Additive Odbas.weierstrass :=
  fun h => by have := h 0 0; rw [add_zero, zero] at this; norm_num at this

theorem multiplicative : ¬ Unary.Multiplicative Odbas.weierstrass :=
  fun h => by have := h 0 0; rw [mul_zero, zero] at this; norm_num at this

theorem subadditive : ¬ Unary.Subadditive Odbas.weierstrass :=
  fun h => by have := h 1 1; rw [one_add_one_eq_two, two, one] at this; norm_num at this

theorem convex : ¬ Unary.Convex Odbas.weierstrass := fun h => by
  -- 0 is between −1 and 1
  have := h 1 (-1) (1 / 2) (by norm_num)
  rw [show 1 / 2 * (1 : ℝ) + (1 - 1 / 2) * -1 = 0 by norm_num, zero, Weierstrass.even, one] at this
  norm_num at this

theorem continuous : Unary.Continuous Odbas.weierstrass := Weierstrass.continuous

theorem differentiable : ¬ Unary.Differentiable Odbas.weierstrass := fun h => nowhere 0 (h 0)

theorem has_unique_fixed_point : ¬ Unary.HasUniqueFixedPoint Odbas.weierstrass :=
  by
  obtain ⟨x, h, e⟩ := intermediate_value_Icc' zero_le_one (f := fun x => weierstrass x - x)
    (continuous.sub continuous_id).continuousOn
    (show (0 : ℝ) ∈ Set.Icc _ _ from ⟨by simp only [one]; norm_num, by simp only [zero]; norm_num⟩)
  exact Twice.two x 2 (sub_eq_zero.mp e) two (by linarith [h.2])

theorem exponential : ¬ Unary.Exponential Odbas.weierstrass :=
  SumsProducts.not_exponential_zero (by rw [zero]; norm_num)

theorem extensive : ¬ Unary.Extensive Odbas.weierstrass :=
  fun h => by have := h 3; linarith [(abs_le.mp (Weierstrass.range 3)).2]

theorem superadditive : ¬ Unary.Superadditive Odbas.weierstrass :=
  fun h => by
  have := h 0 0
  rw [add_zero, Weierstrass.zero] at this; norm_num at this

theorem bounded : Unary.Bounded Odbas.weierstrass :=
  ⟨-2, 2, fun a => abs_le.mp (Weierstrass.range a)⟩

theorem lipschitz : ¬ Unary.Lipschitz Odbas.weierstrass :=
  Slopes.weierstrass

theorem uniformly_continuous : Unary.UniformlyContinuous Odbas.weierstrass :=
  Slopes.weierstrass_uniform

theorem vertically_asymptotic : ¬ Unary.VerticallyAsymptotic Odbas.weierstrass :=
  FarAway.continuous Weierstrass.continuous

theorem horizontally_asymptotic : ¬ Unary.HorizontallyAsymptotic Odbas.weierstrass :=
  FarAway.total_h (FarAway.periodic_real (p := 2) two_pos (fun a x => by simp only [PartialUnary.graph, Weierstrass.turn])
    (Weierstrass.zero)
    (Weierstrass.one) (by norm_num))

theorem obliquely_asymptotic : ¬ Unary.ObliquelyAsymptotic Odbas.weierstrass :=
  FarAway.total_o (FarAway.periodic_real_slant (p := 2) two_pos (fun a x => by simp only [PartialUnary.graph, Weierstrass.turn])
    (Weierstrass.zero))

end unary.real.weierstrass
