import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Odbas.Analysis
import Odbas.Flat
import Odbas.NearMisses
import Odbas.Orbits
import Odbas.RealAsymptotes
import Odbas.Slopes
import Odbas.SumsProducts

/-! (ℝ, e^{−1/…²}) -/

namespace unary.real.flat
open Odbas Odbas.Flat

private theorem up : flat 0 < flat 1 := by rw [zero]; exact pos one_ne_zero
private theorem down : flat 0 < flat (-1) := by rw [zero]; exact pos (by norm_num)

theorem well_defined : Unary.WellDefined Odbas.flat := fun _ _ h => by rw [h]

theorem closed : Unary.Closed Odbas.flat := fun _ => ⟨_, rfl⟩

theorem has_fixed_point : Unary.HasFixedPoint Odbas.flat := ⟨0, zero⟩

theorem anti_identity : ¬ Unary.AntiIdentity Odbas.flat := fun h => h 0 zero

theorem identity : ¬ Unary.Identity Odbas.flat := fun h => (lt_self one_pos).ne (h 1)

theorem constant : ¬ Unary.Constant Odbas.flat := fun h => up.ne (h 0 1)

theorem idempotent : ¬ Unary.Idempotent Odbas.flat :=
  fun h => (lt_self (pos one_ne_zero)).ne (h 1)

theorem unipotent : ¬ Unary.Unipotent Odbas.flat :=
  fun h => (pos (pos one_ne_zero).ne').ne' ((h 1 0).trans ((congrArg flat zero).trans zero))

theorem potent : ¬ Unary.Potent Odbas.flat := fun h => by
  -- from 1, it goes down at each step, and never gets to 0
  have : ∀ n, 0 < Unary.power flat 1 (n + 1) ∧ Unary.power flat 1 (n + 1) ≤ flat 1 := fun n => by
    induction n with
    | zero => exact ⟨pos one_ne_zero, le_rfl⟩
    | succ n ih => exact ⟨pos ih.1.ne', (lt_self ih.1).le.trans ih.2⟩
  obtain ⟨n, h⟩ := h 1
  exact ((lt_self (this n).1).trans_le (this n).2).ne h

theorem injective : ¬ Unary.Injective Odbas.flat := fun h => h 1 (-1) (by norm_num) (neg 1).symm

theorem surjective : ¬ Unary.Surjective Odbas.flat :=
  fun h => by obtain ⟨x, h⟩ := h 1; exact (lt_one x).ne h

theorem increasing : ¬ Unary.Increasing Odbas.flat :=
  fun h => down.not_ge (h (-1) 0 (by norm_num))

theorem decreasing : ¬ Unary.Decreasing Odbas.flat := fun h => up.not_ge (h 0 1 (by norm_num))

theorem strictly_increasing : ¬ Unary.StrictlyIncreasing Odbas.flat :=
  fun h => down.not_gt (h (-1) 0 (by norm_num))

theorem strictly_decreasing : ¬ Unary.StrictlyDecreasing Odbas.flat :=
  fun h => up.not_gt (h 0 1 (by norm_num))

theorem even : Unary.Even Odbas.flat := neg

theorem odd : ¬ Unary.Odd Odbas.flat :=
  fun h => by have := h 1; rw [neg] at this; linarith [pos one_ne_zero]

theorem periodic : ¬ Unary.Periodic Odbas.flat :=
  fun ⟨p, n, h⟩ => (pos n).ne' (by have := h 0; rwa [zero_add, zero] at this)

theorem additive : ¬ Unary.Additive Odbas.flat := fun h => by
  have := h 1 (-1); rw [add_neg_cancel, zero, neg] at this; linarith [pos one_ne_zero]

theorem multiplicative : ¬ Unary.Multiplicative Odbas.flat := fun h => by
  have := h 1 1; rw [mul_one] at this; nlinarith [pos one_ne_zero, lt_one 1]

theorem subadditive : ¬ Unary.Subadditive Odbas.flat := fun h => by
  -- e⁻¹ is more than 2 e⁻⁴, as e³ > 2
  have := h (1 / 2) (1 / 2)
  rw [show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, one, half, show (-1 : ℝ) = 3 + -4 by norm_num, Real.exp_add] at this
  nlinarith [Real.exp_pos (-4), Real.add_one_le_exp (3 : ℝ)]

theorem convex : ¬ Unary.Convex Odbas.flat := fun h => by
  -- a quarter of the way from 0 to 4, it is already over 1/4
  have := h 0 4 (3 / 4) (by norm_num)
  rw [show 3 / 4 * (0 : ℝ) + (1 - 3 / 4) * 4 = 1 by norm_num, zero, one] at this
  have e : (1 : ℝ) / 4 < Real.exp (-1) := by
    rw [Real.exp_neg, ← one_div]
    exact one_div_lt_one_div_of_lt (Real.exp_pos 1) (Real.exp_one_lt_d9.trans (by norm_num))
  linarith [lt_one 4]

theorem smooth : Unary.Smooth Odbas.flat := Flat.smooth

theorem analytic : ¬ Unary.Analytic Odbas.flat := fun h => not_analyticAt (h 0)

theorem analytic_except : Unary.Except.Analytic Odbas.flat 0 := fun _ => analyticAt

theorem has_unique_fixed_point : Unary.HasUniqueFixedPoint Odbas.flat :=
  ⟨0, zero, fun y h => by
    rcases lt_trichotomy y 0 with l | l | l
    · have : flat y = y := h; linarith [nonneg y]
    · exact l
    · exact absurd h (lt_self l).ne⟩

theorem eventually_periodic : ¬ Unary.EventuallyPeriodic Odbas.flat :=
  Orbits.rising (fun x => 0 < x) (fun x => -x) (a := 1) one_pos fun _ h =>
    ⟨pos h.ne', neg_lt_neg (lt_self h)⟩

theorem exponential : ¬ Unary.Exponential Odbas.flat :=
  SumsProducts.not_exponential zero 1 (pos one_ne_zero).ne'

theorem extensive : ¬ Unary.Extensive Odbas.flat :=
  fun h => by have := h 1; linarith [Flat.lt_one 1]

theorem superadditive : ¬ Unary.Superadditive Odbas.flat :=
  fun h => by
  have a := h 2 2
  rw [show (2 : ℝ) + 2 = 4 by norm_num] at a
  have l := Flat.lt_one 4
  have b := Real.add_one_le_exp (-1 / 2 ^ 2 : ℝ)
  rw [Flat.ne two_ne_zero] at a
  norm_num at b a; linarith

theorem bounded : Unary.Bounded Odbas.flat :=
  ⟨0, 1, fun a => ⟨Flat.nonneg a, (Flat.lt_one a).le⟩⟩

theorem lipschitz : Unary.Lipschitz Odbas.flat :=
  Slopes.flat

theorem vertically_asymptotic : ¬ Unary.VerticallyAsymptotic Odbas.flat :=
  FarAway.continuous (Flat.smooth (n := 0)).continuous

theorem obliquely_asymptotic : ¬ Unary.ObliquelyAsymptotic Odbas.flat :=
  FarAway.total_o (FarAway.bounded_real (1) fun a x e => by
  rw [← (show flat a = x from e), abs_of_nonneg (Flat.nonneg a)]; exact (Flat.lt_one a).le)

theorem horizontally_asymptotic : Unary.HorizontallyAsymptotic Odbas.flat :=
  FarAway.horizontal FarAway.flat_settles

end unary.real.flat
