import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Algebra.Ring.Periodic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Odbas.Analysis
import Odbas.Cantor
import Odbas.RealAsymptotes
import Odbas.RealOrbits
import Odbas.Slopes
import Odbas.SumsProducts
import Odbas.Twice

/-! (ℝ, c) -/

namespace unary.real.cantor
open Odbas Odbas.Cantor

private theorem two : cantor 2 = 1 := right (by norm_num)

theorem well_defined : Unary.WellDefined Odbas.cantor := fun _ _ h => by rw [h]

theorem closed : Unary.Closed Odbas.cantor := fun _ => ⟨_, rfl⟩

theorem has_fixed_point : Unary.HasFixedPoint Odbas.cantor := ⟨0, zero⟩

theorem anti_identity : ¬ Unary.AntiIdentity Odbas.cantor := fun h => h 0 zero

theorem identity : ¬ Unary.Identity Odbas.cantor :=
  fun h => by have := h (1 / 3); rw [third] at this; norm_num at this

theorem involutive : ¬ Unary.Involutive Odbas.cantor :=
  fun h => by have := h 2; rw [two, one] at this; norm_num at this

theorem constant : ¬ Unary.Constant Odbas.cantor :=
  fun h => by have := h 0 1; rw [zero, one] at this; exact zero_ne_one this

theorem idempotent : ¬ Unary.Idempotent Odbas.cantor :=
  fun h => by have := h (1 / 4); rw [quarter, third] at this; norm_num at this

theorem unipotent : ¬ Unary.Unipotent Odbas.cantor :=
  fun h => by have := h 0 1; rw [zero, one, zero, one] at this; exact zero_ne_one this

theorem potent : ¬ Unary.Potent Odbas.cantor := fun h => by
  -- the values of 1/9 are 1/4, 1/3, 1/2, 1/2, 1/2…
  have : ∀ n, 1 / 3 ≤ Unary.power cantor (1 / 9) (n + 2) := fun n => by
    induction n with
    | zero => show 1 / 3 ≤ cantor (cantor (1 / 9)); rw [ninth, quarter]
    | succ n ih =>
      have := mono ih; rw [third] at this
      exact le_trans (by norm_num) this
  obtain ⟨n, h⟩ := h (1 / 9)
  have := this n; rw [h, ninth] at this; norm_num at this

theorem injective : ¬ Unary.Injective Odbas.cantor :=
  fun h => h 1 2 (by norm_num) (one.trans two.symm)

theorem surjective : ¬ Unary.Surjective Odbas.cantor :=
  fun h => by obtain ⟨x, h⟩ := h 2; linarith [le_one x]

theorem increasing : Unary.Increasing Odbas.cantor := fun _ _ => mono

theorem strictly_increasing : ¬ Unary.StrictlyIncreasing Odbas.cantor :=
  fun h => by have := h 1 2 (by norm_num); rw [one, two] at this; exact this.false

theorem decreasing : ¬ Unary.Decreasing Odbas.cantor :=
  fun h => by have := h 0 1 zero_le_one; rw [zero, one] at this; norm_num at this

theorem strictly_decreasing : ¬ Unary.StrictlyDecreasing Odbas.cantor :=
  fun h => by have := h 0 1 zero_lt_one; rw [zero, one] at this; norm_num at this

theorem even : ¬ Unary.Even Odbas.cantor :=
  fun h => by have := h 1; rw [left (by norm_num), one] at this; exact zero_ne_one this

theorem odd : ¬ Unary.Odd Odbas.cantor :=
  fun h => by have := h 1; rw [left (by norm_num), one] at this; norm_num at this

theorem periodic : ¬ Unary.Periodic Odbas.cantor := fun ⟨p, n, h⟩ => by
  -- after enough periods, it would go from 0 to 1
  have h : Function.Periodic cantor p := h
  rcases lt_or_gt_of_ne n with l | l
  · obtain ⟨m, hm⟩ := Archimedean.arch 1 (neg_pos.mpr l)
    have := h.nat_mul m 1
    rw [nsmul_eq_mul] at hm
    rw [one, left (by linarith)] at this; exact zero_ne_one this
  · obtain ⟨m, hm⟩ := Archimedean.arch 1 l
    have := h.nat_mul m 0
    rw [nsmul_eq_mul] at hm
    rw [zero, right (by linarith)] at this; exact one_ne_zero this

theorem additive : ¬ Unary.Additive Odbas.cantor := fun h => by
  have := h 1 1; rw [one_add_one_eq_two, two, one] at this; norm_num at this

theorem multiplicative : ¬ Unary.Multiplicative Odbas.cantor := fun h => by
  have := h (1 / 2) (1 / 2)
  rw [show (1 / 2 : ℝ) * (1 / 2) = 1 / 4 by norm_num, half, quarter] at this; norm_num at this

theorem subadditive : Unary.Subadditive Odbas.cantor := Cantor.subadditive

theorem convex : ¬ Unary.Convex Odbas.cantor := fun h => by
  have := h 0 1 (2 / 3) (by norm_num)
  rw [show 2 / 3 * (0 : ℝ) + (1 - 2 / 3) * 1 = 1 / 3 by norm_num, zero, one, third] at this; norm_num at this

theorem continuous : Unary.Continuous Odbas.cantor := Cantor.continuous

theorem differentiable : ¬ Unary.Differentiable Odbas.cantor := fun h => steep (h 0)

theorem has_unique_fixed_point : ¬ Unary.HasUniqueFixedPoint Odbas.cantor :=
  Twice.two 0 1 (zero) (one) (zero_ne_one)

theorem eventually_periodic : Unary.EventuallyPeriodic Odbas.cantor :=
  Orbits.cantor_ends

theorem exponential : ¬ Unary.Exponential Odbas.cantor :=
  SumsProducts.not_exponential zero 1 (one.trans_ne one_ne_zero)

theorem extensive : ¬ Unary.Extensive Odbas.cantor :=
  fun h => by have := h 2; linarith [Cantor.le_one 2]

theorem bounded : Unary.Bounded Odbas.cantor :=
  ⟨0, 1, fun a => ⟨Cantor.nonneg a, Cantor.le_one a⟩⟩

theorem lipschitz : ¬ Unary.Lipschitz Odbas.cantor :=
  Slopes.cantor

theorem uniformly_continuous : Unary.UniformlyContinuous Odbas.cantor :=
  Slopes.cantor_uniform

theorem vertically_asymptotic : ¬ Unary.VerticallyAsymptotic Odbas.cantor :=
  FarAway.continuous Cantor.continuous

theorem obliquely_asymptotic : ¬ Unary.ObliquelyAsymptotic Odbas.cantor :=
  FarAway.total_o (FarAway.bounded_real (1) fun a x e => by
  rw [← (show cantor a = x from e), abs_of_nonneg (Cantor.nonneg a)]; exact Cantor.le_one a)

theorem horizontally_asymptotic : Unary.HorizontallyAsymptotic Odbas.cantor :=
  FarAway.settled 1 (Set.mem_insert _ _) ((Filter.eventually_ge_atTop 1).mono fun a h => Cantor.right h)

end unary.real.cantor
