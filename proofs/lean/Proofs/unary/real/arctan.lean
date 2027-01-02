import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Odbas.Analysis
import Odbas.FixedPoints
import Odbas.RealAsymptotes
import Odbas.Slopes
import Odbas.Steepness
import Odbas.SumsProducts
import Odbas.Twice

/-! (ℝ, arctan) -/

namespace unary.real.arctan
open Odbas

theorem closed : Odbas.Unary.Closed Real.arctan := fun _ => ⟨_, rfl⟩

theorem has_fixed_point : Odbas.Unary.HasFixedPoint Real.arctan := ⟨0, Real.arctan_zero⟩

theorem identity : ¬ Odbas.Unary.Identity Real.arctan :=
  fun h => (Real.arctan_lt_self one_pos).ne (h 1)

theorem constant : ¬ Odbas.Unary.Constant Real.arctan :=
  fun h => by have := h 0 1; norm_num at this; linarith [Real.pi_pos]

theorem unipotent : ¬ Odbas.Unary.Unipotent Real.arctan := fun h => by
  have := Real.arctan_injective (Real.arctan_injective (h 0 1)); norm_num at this

theorem potent : ¬ Odbas.Unary.Potent Real.arctan := fun h => by
  -- from 1, it goes down each time, and stays above 0
  have low : ∀ n, 0 < Unary.power Real.arctan 1 (n + 1) ∧
      Unary.power Real.arctan 1 (n + 1) ≤ Real.arctan 1 := fun n => by
    induction n with
    | zero => exact ⟨Real.arctan_pos.mpr one_pos, le_rfl⟩
    | succ n ih => exact ⟨Real.arctan_pos.mpr ih.1, (Real.arctan_lt_self ih.1).le.trans ih.2⟩
  obtain ⟨n, hn⟩ := h 1
  exact ((Real.arctan_lt_self (low n).1).trans_le (low n).2).ne hn

theorem well_defined : Odbas.Unary.WellDefined Real.arctan := fun _ _ h => by rw [h]

theorem surjective : ¬ Odbas.Unary.Surjective Real.arctan := fun h => by
  obtain ⟨x, hx⟩ := h 2; linarith [Real.arctan_lt_pi_div_two x, Real.pi_le_four]

theorem increasing : Odbas.Unary.Increasing Real.arctan :=
  fun _ _ h => Real.arctan_strictMono.monotone h

theorem strictly_increasing : Odbas.Unary.StrictlyIncreasing Real.arctan :=
  fun _ _ h => Real.arctan_strictMono h

theorem decreasing : ¬ Odbas.Unary.Decreasing Real.arctan := fun h => by
  have := h 0 1 zero_le_one; norm_num at this; linarith [Real.pi_pos]

theorem odd : Odbas.Unary.Odd Real.arctan := Real.arctan_neg

theorem additive : ¬ Odbas.Unary.Additive Real.arctan := fun h => by
  have := h 1 1; rw [Real.arctan_one] at this
  linarith [Real.arctan_lt_pi_div_two (1 + 1)]

theorem multiplicative : ¬ Odbas.Unary.Multiplicative Real.arctan := fun h => by
  have := h 1 1; rw [mul_one, Real.arctan_one] at this
  have l := Real.arctan_lt_self one_pos
  rw [Real.arctan_one] at l; nlinarith [Real.pi_pos]

theorem convex : ¬ Odbas.Unary.Convex Real.arctan := fun h => by
  have := h 0 2 (1 / 2) (by norm_num)
  rw [show (1 / 2 * 0 + (1 - 1 / 2) * 2 : ℝ) = 1 by norm_num, Real.arctan_one, Real.arctan_zero] at this
  linarith [Real.arctan_lt_pi_div_two 2]

theorem analytic : Odbas.Unary.Analytic Real.arctan :=
  fun a => Real.contDiff_arctan.contDiffAt.analyticAt

theorem strictly_decreasing : ¬ Unary.StrictlyDecreasing Real.arctan := fun h => by
  have := h 0 1 one_pos; norm_num at this; linarith [Real.pi_pos]

theorem has_unique_fixed_point : Unary.HasUniqueFixedPoint Real.arctan :=
  ⟨0, Real.arctan_zero, fun _ h => FixedPoints.arctan_eq h⟩

theorem exponential : ¬ Unary.Exponential Real.arctan :=
  SumsProducts.not_exponential Real.arctan_zero 1 (by rw [Real.arctan_one]; positivity)

theorem bounded : Unary.Bounded Real.arctan :=
  ⟨-(Real.pi / 2), Real.pi / 2, fun a => ⟨(Real.neg_pi_div_two_lt_arctan a).le, (Real.arctan_lt_pi_div_two a).le⟩⟩

theorem isometry : ¬ Unary.Isometry Real.arctan :=
  Steepness.not_isometry (-4) 4 (by
    have a := Real.arctan_lt_pi_div_two 4; have b := Real.neg_pi_div_two_lt_arctan 4; have p := Real.pi_lt_four
    intro h
    have h : |Real.arctan (-4) - Real.arctan 4| = 8 := h.trans (by norm_num [Real.dist_eq])
    have := abs_le.mpr (show -Real.pi ≤ Real.arctan (-4) - Real.arctan 4 ∧ Real.arctan (-4) - Real.arctan 4 ≤ Real.pi by rw [Real.arctan_neg]; constructor <;> linarith)
    linarith)

theorem lipschitz : Unary.Lipschitz Real.arctan :=
  Slopes.arctan

theorem vertically_asymptotic : ¬ Unary.VerticallyAsymptotic Real.arctan :=
  FarAway.continuous Real.continuous_arctan

theorem obliquely_asymptotic : ¬ Unary.ObliquelyAsymptotic Real.arctan :=
  FarAway.total_o (FarAway.bounded_real (Real.pi) fun a x e => by
  rw [← (show Real.arctan a = x from e)]; exact abs_le.mpr ⟨by linarith [Real.neg_pi_div_two_lt_arctan a, Real.pi_pos], by linarith [Real.arctan_lt_pi_div_two a, Real.pi_pos]⟩)

theorem horizontally_asymptotic : Unary.HorizontallyAsymptotic Real.arctan :=
  FarAway.horizontal (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds)

end unary.real.arctan
