import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Odbas.Analysis
import Odbas.ErrorFunction
import Odbas.FixedPoints
import Odbas.RealAsymptotes
import Odbas.Reals
import Odbas.Slopes
import Odbas.Steepness
import Odbas.SumsProducts
import Odbas.Twice

/-! (ℝ, erf) -/

namespace unary.real.erf
open Odbas Odbas.Reals

private theorem zero_lt : 0 < erf 1 := erf_zero.symm.trans_lt (erf_strictMono one_pos)
/-- If each number had at least twice the value of its half, there would be no bound. -/
private theorem no_double (h : ∀ x, 0 ≤ x → 2 * erf x ≤ erf (2 * x)) : False := by
  have p : ∀ n : ℕ, 2 ^ n * erf 1 ≤ erf (2 ^ n) := fun n => by
    induction n with
    | zero => simp
    | succ n ih =>
      have := h (2 ^ n) (by positivity)
      rw [pow_succ', mul_assoc]; linarith
  obtain ⟨n, k⟩ := pow_unbounded_of_one_lt (3 / erf 1) one_lt_two
  rw [div_lt_iff₀ zero_lt] at k
  linarith [p n, erf_lt (2 ^ n)]

theorem well_defined : Unary.WellDefined Odbas.Reals.erf := fun _ _ h => by rw [h]

theorem closed : Unary.Closed Odbas.Reals.erf := fun _ => ⟨_, rfl⟩

theorem has_fixed_point : Unary.HasFixedPoint Odbas.Reals.erf := ⟨0, erf_zero⟩

theorem identity : ¬ Unary.Identity Odbas.Reals.erf := fun h => (erf_lt 3).ne (h 3)

theorem constant : ¬ Unary.Constant Odbas.Reals.erf :=
  fun h => (erf_strictMono one_pos).ne (h 0 1)

theorem surjective : ¬ Unary.Surjective Odbas.Reals.erf :=
  fun h => by obtain ⟨x, h⟩ := h 3; exact (erf_lt x).ne h

theorem injective : Unary.Injective Odbas.Reals.erf :=
  fun _ _ n h => n (erf_strictMono.injective h)

theorem involutive : ¬ Unary.Involutive Odbas.Reals.erf := fun h => (erf_lt _).ne (h 3)

theorem idempotent : ¬ Unary.Idempotent Odbas.Reals.erf :=
  fun h => (erf_lt 3).ne (erf_strictMono.injective (h 3))

theorem unipotent : ¬ Unary.Unipotent Odbas.Reals.erf :=
  fun h => zero_ne_one (erf_strictMono.injective (erf_strictMono.injective (h 0 1)))

theorem potent : ¬ Unary.Potent Odbas.Reals.erf := fun h => by
  -- it never gives 3, so that one never comes back to it
  obtain ⟨n, h⟩ := h 3
  exact (erf_lt _).ne (erf_strictMono.injective h)

theorem increasing : Unary.Increasing Odbas.Reals.erf := fun _ _ h => erf_strictMono.monotone h

theorem strictly_increasing : Unary.StrictlyIncreasing Odbas.Reals.erf :=
  fun _ _ h => erf_strictMono h

theorem decreasing : ¬ Unary.Decreasing Odbas.Reals.erf :=
  fun h => (h 0 1 zero_le_one).not_gt (erf_strictMono one_pos)

theorem strictly_decreasing : ¬ Unary.StrictlyDecreasing Odbas.Reals.erf :=
  fun h => (h 0 1 one_pos).not_gt (erf_strictMono one_pos)

theorem odd : Unary.Odd Odbas.Reals.erf := erf_neg

theorem even : ¬ Unary.Even Odbas.Reals.erf :=
  fun h => (erf_strictMono (show (-1 : ℝ) < 1 by norm_num)).ne (h 1)

theorem periodic : ¬ Unary.Periodic Odbas.Reals.erf :=
  fun ⟨p, n, h⟩ => n <| by have := erf_strictMono.injective (h 0); linarith

theorem additive : ¬ Unary.Additive Odbas.Reals.erf :=
  fun h => no_double fun x _ => by rw [two_mul, two_mul]; exact (h x x).ge

theorem subadditive : ¬ Unary.Subadditive Odbas.Reals.erf := fun h => no_double fun x _ => by
  have := h (-x) (-x)
  rw [← neg_add, erf_neg, erf_neg] at this; rw [two_mul, two_mul]; linarith

theorem multiplicative : ¬ Unary.Multiplicative Odbas.Reals.erf := fun h => by
  have e : erf 1 = 1 := by
    have := h 1 1; rw [mul_one] at this
    exact mul_left_cancel₀ zero_lt.ne' (by rw [mul_one]; exact this.symm)
  have big : 1 < erf 2 := e.symm.trans_lt (erf_strictMono one_lt_two)
  have p : ∀ n : ℕ, erf (2 ^ n) = erf 2 ^ n := fun n => by
    induction n with
    | zero => simpa using e
    | succ n ih => rw [pow_succ, h, ih, pow_succ]
  obtain ⟨n, k⟩ := pow_unbounded_of_one_lt 3 big
  exact k.not_gt (p n ▸ erf_lt _)

theorem convex : ¬ Unary.Convex Odbas.Reals.erf := fun h => no_double fun x _ => by
  have := h 0 (2 * x) (1 / 2) (by norm_num)
  rw [show 1 / 2 * 0 + (1 - 1 / 2) * (2 * x) = x by ring, erf_zero] at this; linarith

theorem smooth : Unary.Smooth Odbas.Reals.erf := erf_smooth

theorem has_unique_fixed_point : ¬ Unary.HasUniqueFixedPoint Odbas.Reals.erf :=
  FixedPoints.erf_second.elim fun x ⟨n, h⟩ => Twice.two 0 x erf_zero h n.symm

theorem exponential : ¬ Unary.Exponential Odbas.Reals.erf :=
  SumsProducts.not_exponential erf_zero 1 (erf_zero ▸ erf_strictMono one_pos).ne'

theorem bounded : Unary.Bounded Odbas.Reals.erf :=
  ⟨-3, 3, fun a => ⟨by have := Reals.erf_lt (-a); rw [Reals.erf_neg] at this; linarith, (Reals.erf_lt a).le⟩⟩

theorem isometry : ¬ Unary.Isometry Odbas.Reals.erf :=
  Steepness.not_isometry (-10) 10 (by
    have a := Reals.erf_lt 10; have b := Reals.erf_lt (-10)
    rw [Reals.erf_neg] at b ⊢
    rw [Real.dist_eq, Real.dist_eq]; norm_num
    intro h
    have := abs_le.mpr (show -6 ≤ -Reals.erf 10 - Reals.erf 10 ∧ -Reals.erf 10 - Reals.erf 10 ≤ 6 by constructor <;> linarith)
    linarith)

theorem lipschitz : Unary.Lipschitz Odbas.Reals.erf :=
  Slopes.erf

theorem analytic : Unary.Analytic Odbas.Reals.erf :=
  fun x => ErrorFunction.analyticAt x

theorem vertically_asymptotic : ¬ Unary.VerticallyAsymptotic Odbas.Reals.erf :=
  FarAway.continuous (continuous_iff_continuousAt.mpr fun x => (Reals.erf_hasDerivAt x).continuousAt)

theorem obliquely_asymptotic : ¬ Unary.ObliquelyAsymptotic Odbas.Reals.erf :=
  FarAway.total_o (FarAway.bounded_real (3) fun a x e => by
  rw [← (show Reals.erf a = x from e)]; have := Reals.erf_lt (-a); rw [Reals.erf_neg] at this
  exact abs_le.mpr ⟨by linarith, (Reals.erf_lt a).le⟩)

theorem horizontally_asymptotic : Unary.HorizontallyAsymptotic Odbas.Reals.erf :=
  FarAway.levels_off Reals.erf_strictMono.monotone 3 fun a => (Reals.erf_lt a).le

end unary.real.erf
