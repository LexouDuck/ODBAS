import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Topology.Order.IntermediateValue
import Odbas.Analysis
import Odbas.ComplexOrbits
import Odbas.FixedPoints
import Odbas.RealAsymptotes
import Odbas.Reals
import Odbas.Slopes
import Odbas.Steepness
import Odbas.SumsProducts
import Odbas.Twice

/-! (ℝ, arccot) -/

namespace unary.real.arccot
open Odbas Odbas.Reals

private theorem zero : arccot 0 = Real.pi / 2 := by simp [arccot]
private theorem one : arccot 1 = Real.pi / 4 := by rw [arccot, Real.arctan_one]; ring
private theorem minus : arccot (-1) = 3 * Real.pi / 4 := by rw [arccot, Real.arctan_neg, Real.arctan_one]; ring
private theorem down : StrictAnti arccot := fun _ _ h => sub_lt_sub_left (Real.arctan_strictMono h) _
private theorem pos (x : ℝ) : 0 < arccot x := sub_pos.mpr (Real.arctan_lt_pi_div_two x)
private theorem lt_pi (x : ℝ) : arccot x < Real.pi := by
  have := Real.neg_pi_div_two_lt_arctan x; unfold arccot; linarith
private theorem smooth' {n : WithTop ℕ∞} : ContDiff ℝ n arccot := contDiff_const.sub Real.contDiff_arctan

theorem well_defined : Unary.WellDefined Odbas.Reals.arccot := fun _ _ h => by rw [h]

theorem closed : Unary.Closed Odbas.Reals.arccot := fun _ => ⟨_, rfl⟩

theorem has_fixed_point : Unary.HasFixedPoint Odbas.Reals.arccot := by
  -- arccot(x) − x is above 0 at 0, and below 0 at 2
  have c : ContinuousOn (fun x => arccot x - x) (Set.Icc 0 2) :=
    ((smooth' (n := 0)).continuous.sub continuous_id).continuousOn
  obtain ⟨x, _, h⟩ := intermediate_value_Icc' zero_le_two c (show (0 : ℝ) ∈ Set.Icc _ _ from
    ⟨by have := down (show (0 : ℝ) < 2 by norm_num); rw [zero] at this; linarith [Real.pi_lt_four],
      by simp only [zero]; linarith [Real.pi_pos]⟩)
  exact ⟨x, sub_eq_zero.mp h⟩

theorem identity : ¬ Unary.Identity Odbas.Reals.arccot := fun h => (pos 0).ne' (h 0)

theorem constant : ¬ Unary.Constant Odbas.Reals.arccot := fun h => (down zero_lt_one).ne' (h 0 1)

theorem surjective : ¬ Unary.Surjective Odbas.Reals.arccot :=
  fun h => by obtain ⟨x, h⟩ := h 0; exact (pos x).ne' h

theorem injective : Unary.Injective Odbas.Reals.arccot := fun _ _ n h => n (down.injective h)

theorem involutive : ¬ Unary.Involutive Odbas.Reals.arccot := fun h => (pos _).ne' (h 0)

theorem idempotent : ¬ Unary.Idempotent Odbas.Reals.arccot :=
  fun h => (pos 0).ne' (down.injective (h 0))

theorem unipotent : ¬ Unary.Unipotent Odbas.Reals.arccot :=
  fun h => zero_ne_one (down.injective (down.injective (h 0 1)))

theorem potent : ¬ Unary.Potent Odbas.Reals.arccot := fun h => by
  -- it never gives 0, so that one never comes back to it
  obtain ⟨n, h⟩ := h 0
  exact (pos _).ne' (down.injective h)

theorem decreasing : Unary.Decreasing Odbas.Reals.arccot := fun _ _ h => down.antitone h

theorem strictly_decreasing : Unary.StrictlyDecreasing Odbas.Reals.arccot := fun _ _ h => down h

theorem increasing : ¬ Unary.Increasing Odbas.Reals.arccot :=
  fun h => (h 0 1 zero_le_one).not_gt (down one_pos)

theorem strictly_increasing : ¬ Unary.StrictlyIncreasing Odbas.Reals.arccot :=
  fun h => (h 0 1 one_pos).not_gt (down one_pos)

theorem even : ¬ Unary.Even Odbas.Reals.arccot :=
  fun h => (down (show (-1 : ℝ) < 1 by norm_num)).ne' (h 1)

theorem odd : ¬ Unary.Odd Odbas.Reals.arccot :=
  fun h => by have := h 1; linarith [pos 1, pos (-1)]

theorem periodic : ¬ Unary.Periodic Odbas.Reals.arccot :=
  fun ⟨p, n, h⟩ => n <| by have := down.injective (h 0); linarith

theorem additive : ¬ Unary.Additive Odbas.Reals.arccot :=
  fun h => by have := h 0 0; rw [add_zero] at this; linarith [pos 0]

theorem subadditive : Unary.Subadditive Odbas.Reals.arccot := fun a b => by
  suffices h : Real.arctan a + Real.arctan b ≤ Real.pi / 2 + Real.arctan (a + b) by unfold arccot; linarith
  rcases le_total 0 a with ha | ha
  · linarith [Real.arctan_lt_pi_div_two a, Real.arctan_strictMono.monotone (show b ≤ a + b by linarith)]
  rcases le_total 0 b with hb | hb
  · linarith [Real.arctan_lt_pi_div_two b, Real.arctan_strictMono.monotone (show a ≤ a + b by linarith)]
  · linarith [Real.neg_pi_div_two_lt_arctan (a + b), (Real.arctan_strictMono.monotone ha).trans_eq Real.arctan_zero,
      (Real.arctan_strictMono.monotone hb).trans_eq Real.arctan_zero]

theorem multiplicative : ¬ Unary.Multiplicative Odbas.Reals.arccot := fun h => by
  have := h 0 0; rw [mul_zero, zero] at this; nlinarith [Real.pi_gt_three]

theorem convex : ¬ Unary.Convex Odbas.Reals.arccot := fun h => by
  have := h (-3) 0 (1 / 3) (by norm_num)
  rw [show (1 / 3 * -3 + (1 - 1 / 3) * 0 : ℝ) = -1 by norm_num, minus, zero] at this
  linarith [lt_pi (-3), Real.pi_pos]

theorem analytic : Unary.Analytic Odbas.Reals.arccot := fun _ => smooth'.contDiffAt.analyticAt

theorem has_unique_fixed_point : Unary.HasUniqueFixedPoint Odbas.Reals.arccot :=
  FixedPoints.once (FixedPoints.arccot_strictAnti.strictAntiOn Set.univ) (fun _ h => ⟨trivial, h⟩) has_fixed_point

theorem eventually_periodic : ¬ Unary.EventuallyPeriodic Odbas.Reals.arccot :=
  Orbits.real_arccot

theorem exponential : ¬ Unary.Exponential Odbas.Reals.arccot :=
  SumsProducts.not_exponential_zero fun h => by
    have : Odbas.Reals.arccot 0 = Real.pi / 2 := by rw [Odbas.Reals.arccot, Real.arctan_zero, sub_zero]
    rw [this] at h; nlinarith [Real.pi_gt_three]

theorem extensive : ¬ Unary.Extensive Odbas.Reals.arccot :=
  fun h => by
  have := h 4
  have b := Real.arctan_pos.mpr (show (0 : ℝ) < 4 by norm_num)
  have : (4 : ℝ) ≤ Real.pi / 2 - Real.arctan 4 := this
  linarith [Real.pi_lt_four]

theorem bounded : Unary.Bounded Odbas.Reals.arccot :=
  ⟨0, Real.pi, fun a => by
  show 0 ≤ Real.pi / 2 - Real.arctan a ∧ Real.pi / 2 - Real.arctan a ≤ Real.pi
  constructor <;> linarith [Real.neg_pi_div_two_lt_arctan a, Real.arctan_lt_pi_div_two a]⟩

theorem isometry : ¬ Unary.Isometry Odbas.Reals.arccot :=
  Steepness.not_isometry (-4) 4 (by
    have a := Real.arctan_lt_pi_div_two 4; have b := Real.neg_pi_div_two_lt_arctan 4; have p := Real.pi_lt_four
    intro h
    have h : |Real.pi / 2 - Real.arctan (-4) - (Real.pi / 2 - Real.arctan 4)| = 8 := h.trans (by norm_num [Real.dist_eq])
    have := abs_le.mpr (show -Real.pi ≤ Real.pi / 2 - Real.arctan (-4) - (Real.pi / 2 - Real.arctan 4) ∧ Real.pi / 2 - Real.arctan (-4) - (Real.pi / 2 - Real.arctan 4) ≤ Real.pi by rw [Real.arctan_neg]; constructor <;> linarith)
    linarith)

theorem lipschitz : Unary.Lipschitz Odbas.Reals.arccot :=
  Slopes.arccot

theorem vertically_asymptotic : ¬ Unary.VerticallyAsymptotic Odbas.Reals.arccot :=
  FarAway.continuous (continuous_const.sub Real.continuous_arctan)

theorem obliquely_asymptotic : ¬ Unary.ObliquelyAsymptotic Odbas.Reals.arccot :=
  FarAway.total_o (FarAway.bounded_real (Real.pi) fun a x e => by
  rw [← (show Real.pi / 2 - Real.arctan a = x from e)]; exact abs_le.mpr ⟨by linarith [Real.arctan_lt_pi_div_two a, Real.pi_pos], by linarith [Real.neg_pi_div_two_lt_arctan a, Real.pi_pos]⟩)

theorem horizontally_asymptotic : Unary.HorizontallyAsymptotic Odbas.Reals.arccot :=
  FarAway.horizontal (tendsto_const_nhds.sub (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds))

end unary.real.arccot
