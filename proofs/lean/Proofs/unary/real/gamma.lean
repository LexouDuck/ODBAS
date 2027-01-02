import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Odbas.Bounds
import Odbas.ComplexOrbits
import Odbas.Domains
import Odbas.FixedPoints
import Odbas.Gamma
import Odbas.RealAsymptotes
import Odbas.Slopes
import Odbas.Steepness
import Odbas.SumsProducts
import Odbas.Twice

/-! (ℝ, Γ) -/

namespace unary.real.gamma
open Odbas Odbas.Domains

private theorem v1 : (fun a b => Real.Gamma a ≠ 0 ∧ Real.Gamma a = b : ℝ → ℝ → Prop) 1 1 := ⟨by rw [Gamma.one]; norm_num, Gamma.one⟩
private theorem v2 : (fun a b => Real.Gamma a ≠ 0 ∧ Real.Gamma a = b : ℝ → ℝ → Prop) 2 1 := ⟨by rw [Gamma.two]; norm_num, Gamma.two⟩
private theorem v3 : (fun a b => Real.Gamma a ≠ 0 ∧ Real.Gamma a = b : ℝ → ℝ → Prop) 3 2 := ⟨by rw [Gamma.three]; norm_num, Gamma.three⟩
private theorem v4 : (fun a b => Real.Gamma a ≠ 0 ∧ Real.Gamma a = b : ℝ → ℝ → Prop) 4 6 := ⟨by rw [Gamma.four]; norm_num, Gamma.four⟩
private theorem no : ¬ Real.Gamma 0 ≠ 0 := not_not.mpr Real.Gamma_zero

theorem well_defined :
    PartialUnary.WellDefined (fun a b => Real.Gamma a ≠ 0 ∧ Real.Gamma a = b : ℝ → ℝ → Prop) :=
  wellDefined

theorem closed :
    ¬ PartialUnary.Closed (fun a b => Real.Gamma a ≠ 0 ∧ Real.Gamma a = b : ℝ → ℝ → Prop) :=
  not_closed no

theorem identity :
    ¬ PartialUnary.Identity (fun a b => Real.Gamma a ≠ 0 ∧ Real.Gamma a = b : ℝ → ℝ → Prop) :=
  not_identity no

theorem involutive :
    ¬ PartialUnary.Involutive (fun a b => Real.Gamma a ≠ 0 ∧ Real.Gamma a = b : ℝ → ℝ → Prop) :=
  not_involutive no

theorem has_fixed_point :
    PartialUnary.HasFixedPoint (fun a b => Real.Gamma a ≠ 0 ∧ Real.Gamma a = b : ℝ → ℝ → Prop) :=
  ⟨1, v1⟩

theorem anti_identity :
    ¬ PartialUnary.AntiIdentity (fun a b => Real.Gamma a ≠ 0 ∧ Real.Gamma a = b : ℝ → ℝ → Prop) :=
  not_antiIdentity v1

theorem constant :
    ¬ PartialUnary.Constant (fun a b => Real.Gamma a ≠ 0 ∧ Real.Gamma a = b : ℝ → ℝ → Prop) :=
  not_constant v1 (b := 0) fun h => no h.1

theorem idempotent :
    ¬ PartialUnary.Idempotent (fun a b => Real.Gamma a ≠ 0 ∧ Real.Gamma a = b : ℝ → ℝ → Prop) :=
  fun h => by
  -- Γ(Γ(4)) = Γ(6) = 5!, and Γ(4) = 6
  have e := ((h 4 6).mpr v4)
  obtain ⟨x, ⟨_, k⟩, _, l⟩ := e
  rw [Gamma.four] at k; subst k
  obtain ⟨m, m7, e⟩ := Gamma.up (le_refl 6)
  have : m = 6 := by exact_mod_cast e.symm.trans l
  omega

theorem unipotent :
    ¬ PartialUnary.Unipotent (fun a b => Real.Gamma a ≠ 0 ∧ Real.Gamma a = b : ℝ → ℝ → Prop) :=
  not_unipotent v1 v1 no

theorem potent :
    ¬ PartialUnary.Potent (fun a b => Real.Gamma a ≠ 0 ∧ Real.Gamma a = b : ℝ → ℝ → Prop) :=
  fun h => by
  -- 4, 6, 120… never goes back down
  obtain ⟨n, h⟩ := h 4
  have up : ∀ n v, PartialUnary.Power (fun a b => Real.Gamma a ≠ 0 ∧ Real.Gamma a = b : ℝ → ℝ → Prop) 4 (n + 1) v → ∃ m : ℕ, 6 ≤ m ∧ v = m := fun n => by
    induction n with
    | zero => rintro v ⟨x, rfl, _, k⟩; exact ⟨6, le_rfl, by rw [← k, Gamma.four]; norm_num⟩
    | succ n ih =>
      rintro v ⟨y, k, _, l⟩
      obtain ⟨m, m6, rfl⟩ := ih y k
      obtain ⟨q, q7, e⟩ := Gamma.up m6
      exact ⟨q, by omega, by rw [← l, e]⟩
  obtain ⟨y, k, _, l⟩ := (h 6).mpr v4
  obtain ⟨m, m6, rfl⟩ := up n y k
  obtain ⟨q, q7, e⟩ := Gamma.up m6
  have : q = 6 := by exact_mod_cast e.symm.trans l
  omega

theorem injective :
    ¬ PartialUnary.Injective (fun a b => Real.Gamma a ≠ 0 ∧ Real.Gamma a = b : ℝ → ℝ → Prop) :=
  fun h => absurd (h 1 2 1 v1 v2) (by norm_num)

theorem surjective :
    ¬ PartialUnary.Surjective (fun a b => Real.Gamma a ≠ 0 ∧ Real.Gamma a = b : ℝ → ℝ → Prop) :=
  fun h => by obtain ⟨x, h, e⟩ := h 0; exact h e

theorem increasing :
    ¬ PartialUnary.Increasing (fun a b => Real.Gamma a ≠ 0 ∧ Real.Gamma a = b : ℝ → ℝ → Prop) :=
  not_increasing (a := 1 / 2) (b := 1) ⟨(one_pos.trans Gamma.half).ne', rfl⟩ v1 (by norm_num) Gamma.half.not_ge

theorem strictly_increasing :
    ¬ PartialUnary.StrictlyIncreasing (fun a b => Real.Gamma a ≠ 0 ∧ Real.Gamma a = b : ℝ → ℝ → Prop) :=
  not_strictlyIncreasing v1 v2 (by norm_num) (by norm_num)

theorem decreasing :
    ¬ PartialUnary.Decreasing (fun a b => Real.Gamma a ≠ 0 ∧ Real.Gamma a = b : ℝ → ℝ → Prop) :=
  not_decreasing v1 v3 (by norm_num) (by norm_num)

theorem strictly_decreasing :
    ¬ PartialUnary.StrictlyDecreasing (fun a b => Real.Gamma a ≠ 0 ∧ Real.Gamma a = b : ℝ → ℝ → Prop) :=
  not_strictlyDecreasing v1 v2 (by norm_num) (by norm_num)

theorem even :
    ¬ PartialUnary.Even (fun a b => Real.Gamma a ≠ 0 ∧ Real.Gamma a = b : ℝ → ℝ → Prop) :=
  not_even v1 fun h => h.1 Gamma.minus_one

theorem odd : ¬ PartialUnary.Odd (fun a b => Real.Gamma a ≠ 0 ∧ Real.Gamma a = b : ℝ → ℝ → Prop) :=
  not_odd v1 fun h => h.1 Gamma.minus_one

theorem periodic :
    ¬ PartialUnary.Periodic (fun a b => Real.Gamma a ≠ 0 ∧ Real.Gamma a = b : ℝ → ℝ → Prop) :=
  fun ⟨p, n, h⟩ => n <| by
  -- as Γ(0) is not defined, neither would be Γ(p) nor Γ(−p), and one of these numbers is above 0
  have a : Real.Gamma p = 0 := by
    by_contra k; exact no ((h 0 _).mpr (by rw [zero_add]; exact ⟨k, rfl⟩)).1
  have b : Real.Gamma (-p) = 0 := by
    by_contra k
    have := ((h (-p) _).mp ⟨k, rfl⟩).1
    rw [neg_add_cancel] at this; exact no this
  rcases lt_trichotomy p 0 with l | l | l
  · exact absurd b (Real.Gamma_pos_of_pos (by linarith)).ne'
  · exact l
  · exact absurd a (Real.Gamma_pos_of_pos l).ne'

theorem additive :
    ¬ PartialUnary.Additive (fun a b => Real.Gamma a ≠ 0 ∧ Real.Gamma a = b : ℝ → ℝ → Prop) :=
  not_additive v2 v2 fun ⟨_, h⟩ => by
  rw [show (2 + 2 : ℝ) = 4 by norm_num, Gamma.four] at h; norm_num at h

theorem subadditive :
    ¬ PartialUnary.Subadditive (fun a b => Real.Gamma a ≠ 0 ∧ Real.Gamma a = b : ℝ → ℝ → Prop) :=
  not_subadditive v2 v2 fun _ h => by
  rw [show (2 + 2 : ℝ) = 4 by norm_num, Gamma.four] at h; norm_num at h

theorem multiplicative :
    ¬ PartialUnary.Multiplicative (fun a b => Real.Gamma a ≠ 0 ∧ Real.Gamma a = b : ℝ → ℝ → Prop) :=
  not_multiplicative v2 v2 fun ⟨_, h⟩ => by
  rw [show (2 * 2 : ℝ) = 4 by norm_num, Gamma.four] at h; norm_num at h

theorem convex :
    ¬ PartialUnary.Convex (fun a b => Real.Gamma a ≠ 0 ∧ Real.Gamma a = b : ℝ → ℝ → Prop) :=
  fun h => by
  -- halfway between −1/2 and 1/2, it is not defined
  have m : Real.Gamma (-1 / 2) ≠ 0 := fun k => by
    have := Real.Gamma_add_one (s := -1 / 2) (by norm_num)
    rw [k, mul_zero, show (-1 / 2 + 1 : ℝ) = 1 / 2 by norm_num] at this
    exact (one_pos.trans Gamma.half).ne' this
  obtain ⟨_, ⟨k, _⟩, _⟩ := h (-1 / 2) (1 / 2) (1 / 2) _ _ ⟨m, rfl⟩ ⟨(one_pos.trans Gamma.half).ne', rfl⟩
    (by norm_num)
  exact k (by rw [show (1 / 2 * (-1 / 2) + (1 - 1 / 2) * (1 / 2) : ℝ) = 0 by norm_num, Real.Gamma_zero])

theorem continuous :
    PartialUnary.Continuous (fun a b => Real.Gamma a ≠ 0 ∧ Real.Gamma a = b : ℝ → ℝ → Prop) :=
  Gamma.regular.continuous

theorem differentiable :
    PartialUnary.Differentiable (fun a b => Real.Gamma a ≠ 0 ∧ Real.Gamma a = b : ℝ → ℝ → Prop) :=
  Gamma.regular.differentiable

theorem continuously_differentiable :
    PartialUnary.ContinuouslyDifferentiable (fun a b => Real.Gamma a ≠ 0 ∧ Real.Gamma a = b : ℝ → ℝ → Prop) :=
  Gamma.regular.continuouslyDifferentiable

theorem smooth :
    PartialUnary.Smooth (fun a b => Real.Gamma a ≠ 0 ∧ Real.Gamma a = b : ℝ → ℝ → Prop) :=
  Gamma.regular.smooth

theorem analytic :
    PartialUnary.Analytic (fun a b => Real.Gamma a ≠ 0 ∧ Real.Gamma a = b : ℝ → ℝ → Prop) :=
  Gamma.regular.analytic

theorem has_unique_fixed_point :
    ¬ PartialUnary.HasUniqueFixedPoint (fun a b => Real.Gamma a ≠ 0 ∧ Real.Gamma a = b : ℝ → ℝ → Prop) :=
  FixedPoints.gamma_second.elim fun x ⟨n, h⟩ => Twice.two 1 x v1 h n.symm

theorem eventually_periodic :
    ¬ PartialUnary.EventuallyPeriodic (fun a b => Real.Gamma a ≠ 0 ∧ Real.Gamma a = b : ℝ → ℝ → Prop) :=
  Orbits.gamma well_defined (Nat.cast : ℕ → ℝ) Nat.cast_injective fun n h =>
    ⟨by rw [Orbits.gamma_up h]; exact_mod_cast (Nat.factorial_pos _).ne', Orbits.gamma_up h⟩

theorem exponential :
    ¬ PartialUnary.Exponential (fun a b => Real.Gamma a ≠ 0 ∧ Real.Gamma a = b : ℝ → ℝ → Prop) :=
  SumsProducts.partial_exponential v2 v2 fun h => by
    have h := h.2; rw [show (2 + 2 : ℝ) = 4 by norm_num, Gamma.four] at h; norm_num at h

theorem logarithmic :
    ¬ PartialUnary.Logarithmic (fun a b => Real.Gamma a ≠ 0 ∧ Real.Gamma a = b : ℝ → ℝ → Prop) :=
  SumsProducts.partial_logarithmic_one well_defined v1 one_ne_zero

theorem extensive :
    ¬ PartialUnary.Extensive (fun a b => Real.Gamma a ≠ 0 ∧ Real.Gamma a = b : ℝ → ℝ → Prop) :=
  fun h => absurd (h 2 1 ⟨by rw [Gamma.two]; exact one_ne_zero, Gamma.two⟩) (by norm_num)

theorem superadditive :
    ¬ PartialUnary.Superadditive (fun a b => Real.Gamma a ≠ 0 ∧ Real.Gamma a = b : ℝ → ℝ → Prop) :=
  fun h => by
  have g : Real.Gamma 1 = 1 := Real.Gamma_one
  obtain ⟨v, ⟨_, k⟩, l⟩ := h 1 1 1 1 ⟨by rw [g]; exact one_ne_zero, g⟩ ⟨by rw [g]; exact one_ne_zero, g⟩
  rw [one_add_one_eq_two, Gamma.two] at k
  linarith

theorem bounded :
    ¬ PartialUnary.Bounded (fun a b => Real.Gamma a ≠ 0 ∧ Real.Gamma a = b : ℝ → ℝ → Prop) :=
  Bounds.not_bounded_part fun n => by
    have e : Real.Gamma ((⌈n⌉₊ + 2 : ℕ) : ℝ) = ((⌈n⌉₊ + 1).factorial : ℝ) := by
      have := Real.Gamma_nat_eq_factorial (⌈n⌉₊ + 1); push_cast at this ⊢; rw [← this]; congr 1; ring
    refine ⟨((⌈n⌉₊ + 2 : ℕ) : ℝ), ((⌈n⌉₊ + 1).factorial : ℝ), ?_, ?_⟩
    · exact ⟨by rw [e]; exact Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _), e⟩
    · have : ((⌈n⌉₊ + 1 : ℕ) : ℝ) ≤ ((⌈n⌉₊ + 1).factorial : ℝ) := by exact_mod_cast Nat.self_le_factorial _
      push_cast at this; linarith [Nat.le_ceil n]

theorem concave :
    ¬ PartialUnary.Concave (fun a b => Real.Gamma a ≠ 0 ∧ Real.Gamma a = b : ℝ → ℝ → Prop) :=
  fun h => by
  obtain ⟨v, k, l⟩ := h 1 3 (1 / 2) 1 2 ⟨by rw [Real.Gamma_one]; exact one_ne_zero, Real.Gamma_one⟩ ⟨by rw [Gamma.three]; exact two_ne_zero, Gamma.three⟩ ⟨by norm_num, by norm_num⟩
  obtain ⟨_, k⟩ := k
  rw [show (1 / 2 * 1 + (1 - 1 / 2) * 3 : ℝ) = 2 by norm_num, Gamma.two] at k
  linarith

theorem isometry :
    ¬ PartialUnary.Isometry (fun a b => Real.Gamma a ≠ 0 ∧ Real.Gamma a = b : ℝ → ℝ → Prop) :=
  Steepness.not_isometry_part ⟨by rw [Real.Gamma_one]; exact one_ne_zero, Real.Gamma_one⟩ ⟨by rw [Gamma.two]; exact one_ne_zero, Gamma.two⟩ (by norm_num [Real.dist_eq])

theorem uniformly_continuous :
    ¬ PartialUnary.UniformlyContinuous (fun a b => Real.Gamma a ≠ 0 ∧ Real.Gamma a = b : ℝ → ℝ → Prop) :=
  Slopes.gamma

theorem lipschitz :
    ¬ PartialUnary.Lipschitz (fun a b => Real.Gamma a ≠ 0 ∧ Real.Gamma a = b : ℝ → ℝ → Prop) :=
  fun h => uniformly_continuous (Steepness.uniform_part h)

theorem vertically_asymptotic :
    PartialUnary.VerticallyAsymptotic (fun a b => Real.Gamma a ≠ 0 ∧ Real.Gamma a = b : ℝ → ℝ → Prop) :=
  FarAway.right_of 0 FarAway.far_top (FarAway.after.mono fun _ h => (Real.Gamma_pos_of_pos h).ne') Slopes.gamma_up

theorem horizontally_asymptotic :
    ¬ PartialUnary.HorizontallyAsymptotic (fun a b => Real.Gamma a ≠ 0 ∧ Real.Gamma a = b : ℝ → ℝ → Prop) :=
  FarAway.not_horizontal_real
    (FarAway.flees_up (fun n => n + 3) (fun n => (n + 2).factorial) (fun n => by linarith) (fun n => by
      rw [show (n : ℝ) + 3 = (n + 2 : ℕ) + 1 by push_cast; ring, Real.Gamma_nat_eq_factorial]; exact ⟨by positivity, rfl⟩) fun n => by exact_mod_cast (Nat.le_add_right n 2).trans (Nat.self_le_factorial _))
    (FarAway.flees_down (fun n => (FarAway.gamma_down n).choose) (fun n => Real.Gamma (FarAway.gamma_down n).choose) (fun n => (FarAway.gamma_down n).choose_spec.1)
      (fun n => ⟨(FarAway.gamma_down n).choose_spec.2.1, rfl⟩) fun n => (FarAway.gamma_down n).choose_spec.2.2.1)

theorem obliquely_asymptotic :
    ¬ PartialUnary.ObliquelyAsymptotic (fun a b => Real.Gamma a ≠ 0 ∧ Real.Gamma a = b : ℝ → ℝ → Prop) :=
  FarAway.not_oblique_real
    (FarAway.fast_up (fun n => n + 3) (fun n => (n + 2).factorial) (fun n => by linarith) (fun n => by
      rw [show (n : ℝ) + 3 = (n + 2 : ℕ) + 1 by push_cast; ring, Real.Gamma_nat_eq_factorial]; exact ⟨by positivity, rfl⟩) fun n => by exact_mod_cast FarAway.gamma_big n)
    (FarAway.fast_down (fun n => (FarAway.gamma_down n).choose) (fun n => Real.Gamma (FarAway.gamma_down n).choose) (fun n => (FarAway.gamma_down n).choose_spec.1)
      (fun n => ⟨(FarAway.gamma_down n).choose_spec.2.1, rfl⟩) fun n => (FarAway.gamma_down n).choose_spec.2.2.2)

end unary.real.gamma
