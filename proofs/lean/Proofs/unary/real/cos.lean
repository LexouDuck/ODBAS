import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Topology.Order.IntermediateValue
import Odbas.Analysis
import Odbas.ComplexOrbits
import Odbas.FixedPoints
import Odbas.RealAsymptotes
import Odbas.Slopes
import Odbas.Twice

/-! (ℝ, cos) -/

namespace unary.real.cos
open Odbas

private theorem cos_one : Real.cos 1 ≠ 1 := fun h => by
  have := (Real.cos_eq_one_iff_of_lt_of_lt (by linarith [Real.pi_pos]) (by linarith [Real.two_le_pi])).mp h
  exact one_ne_zero this

theorem closed : Odbas.Unary.Closed Real.cos := fun _ => ⟨_, rfl⟩

theorem has_fixed_point : Odbas.Unary.HasFixedPoint Real.cos := by
  -- cos x − x goes from above 0 to below it
  obtain ⟨x, _, hx⟩ := intermediate_value_Icc' (f := fun x => Real.cos x - x) zero_le_one
    (Real.continuous_cos.sub continuous_id).continuousOn
    (show (0 : ℝ) ∈ Set.Icc _ _ by constructor <;> simp [Real.cos_le_one])
  exact ⟨x, sub_eq_zero.mp hx⟩

theorem identity : ¬ Odbas.Unary.Identity Real.cos := fun h => by have := h 0; norm_num at this

theorem constant : ¬ Odbas.Unary.Constant Real.cos :=
  fun h => by have := h 0 Real.pi; norm_num at this

theorem idempotent : ¬ Odbas.Unary.Idempotent Real.cos := fun h => by
  have := h 0; rw [Real.cos_zero] at this; exact cos_one this

theorem unipotent : ¬ Odbas.Unary.Unipotent Real.cos := fun h => by
  have := h 0 (Real.pi / 2); rw [Real.cos_zero, Real.cos_pi_div_two, Real.cos_zero] at this
  exact cos_one this

theorem potent : ¬ Odbas.Unary.Potent Real.cos := fun h => by
  -- from 0: 1, cos(1), cos(cos(1))… is above 0 from then on, so its cosine is not 1
  have low : ∀ n, |Unary.power Real.cos 0 n| ≤ 1 := fun n => by
    cases n with
    | zero => simp [Unary.power]
    | succ n => exact Real.abs_cos_le_one _
  obtain ⟨n, hn⟩ := h 0
  have pos : 0 < Unary.power Real.cos 0 (n + 1) := Real.cos_pos_of_le_one (low n)
  have le : Unary.power Real.cos 0 (n + 1) ≤ 1 := Real.cos_le_one _
  rw [Real.cos_zero] at hn
  have := (Real.cos_eq_one_iff_of_lt_of_lt (by linarith [Real.pi_pos]) (by linarith [Real.two_le_pi])).mp hn
  exact pos.ne' this

theorem well_defined : Odbas.Unary.WellDefined Real.cos := fun _ _ h => by rw [h]

theorem injective : ¬ Odbas.Unary.Injective Real.cos :=
  fun h => h 0 (2 * Real.pi) (by simp [Real.pi_ne_zero]) (by simp)

theorem surjective : ¬ Odbas.Unary.Surjective Real.cos := fun h => by
  obtain ⟨x, hx⟩ := h 2; linarith [Real.cos_le_one x]

theorem increasing : ¬ Odbas.Unary.Increasing Real.cos :=
  fun h => by have := h 0 Real.pi Real.pi_pos.le; norm_num at this

theorem decreasing : ¬ Odbas.Unary.Decreasing Real.cos := fun h => by
  have := h Real.pi (2 * Real.pi) (by linarith [Real.pi_pos]); norm_num at this

theorem even : Odbas.Unary.Even Real.cos := Real.cos_neg

theorem odd : ¬ Odbas.Unary.Odd Real.cos := fun h => by have := h 0; norm_num at this

theorem periodic : Odbas.Unary.Periodic Real.cos :=
  ⟨2 * Real.pi, by simp [Real.pi_ne_zero], Real.cos_add_two_pi⟩

theorem additive : ¬ Odbas.Unary.Additive Real.cos := fun h => by have := h 0 0; norm_num at this

theorem multiplicative : ¬ Odbas.Unary.Multiplicative Real.cos :=
  fun h => by have := h 0 Real.pi; norm_num at this

theorem subadditive : ¬ Odbas.Unary.Subadditive Real.cos := fun h => by
  have := h Real.pi Real.pi; rw [← two_mul] at this; norm_num at this

theorem convex : ¬ Odbas.Unary.Convex Real.cos := fun h => by
  have := h (-Real.pi) Real.pi (1 / 2) (by norm_num)
  rw [show 1 / 2 * -Real.pi + (1 - 1 / 2) * Real.pi = 0 by ring] at this; norm_num at this

theorem analytic : Odbas.Unary.Analytic Real.cos := fun _ => Real.analyticAt_cos

theorem has_unique_fixed_point : Unary.HasUniqueFixedPoint Real.cos :=
  FixedPoints.cos_unique

theorem eventually_periodic : ¬ Unary.EventuallyPeriodic Real.cos :=
  Orbits.real_cos

theorem exponential : ¬ Unary.Exponential Real.cos :=
  fun h => by have := h (Real.pi / 2) (Real.pi / 2); rw [add_halves] at this; norm_num at this

theorem extensive : ¬ Unary.Extensive Real.cos :=
  fun h => absurd (h 2) (by linarith [Real.cos_le_one 2])

theorem superadditive : ¬ Unary.Superadditive Real.cos :=
  fun h => by
  have := h 0 0
  rw [add_zero, Real.cos_zero] at this; norm_num at this

theorem bounded : Unary.Bounded Real.cos :=
  ⟨-1, 1, fun a => ⟨Real.neg_one_le_cos a, Real.cos_le_one a⟩⟩

theorem lipschitz : Unary.Lipschitz Real.cos :=
  Slopes.cos

theorem vertically_asymptotic : ¬ Unary.VerticallyAsymptotic Real.cos :=
  FarAway.continuous Real.continuous_cos

theorem horizontally_asymptotic : ¬ Unary.HorizontallyAsymptotic Real.cos :=
  FarAway.total_h (FarAway.periodic_real (p := 2 * Real.pi) Real.two_pi_pos (fun a x => by simp only [PartialUnary.graph, Real.cos_add_two_pi])
    (Real.cos_zero)
    (Real.cos_pi_div_two) (by norm_num))

theorem obliquely_asymptotic : ¬ Unary.ObliquelyAsymptotic Real.cos :=
  FarAway.total_o (FarAway.periodic_real_slant (p := 2 * Real.pi) Real.two_pi_pos (fun a x => by simp only [PartialUnary.graph, Real.cos_add_two_pi])
    (Real.cos_zero))

end unary.real.cos
