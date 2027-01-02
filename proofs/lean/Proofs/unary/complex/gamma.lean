import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Odbas.ComplexAsymptotes
import Odbas.ComplexOrbits
import Odbas.ComplexSlopes
import Odbas.Domains
import Odbas.FarAway
import Odbas.FixedPoints
import Odbas.Gamma
import Odbas.Steepness
import Odbas.SumsProducts
import Odbas.Twice

/-! (ℂ, Γ) -/

namespace unary.complex.gamma
open Odbas Odbas.Domains

private theorem val1 : Complex.Gamma 1 = 1 := by
  have := Complex.Gamma_ofReal 1; rw [Gamma.one] at this; exact_mod_cast this
private theorem v1 : (fun a b => Complex.Gamma a ≠ 0 ∧ Complex.Gamma a = b : ℂ → ℂ → Prop) 1 1 := ⟨by rw [val1]; norm_num, val1⟩
private theorem val2 : Complex.Gamma 2 = 1 := by
  have := Complex.Gamma_ofReal 2; rw [Gamma.two] at this; exact_mod_cast this
private theorem v2 : (fun a b => Complex.Gamma a ≠ 0 ∧ Complex.Gamma a = b : ℂ → ℂ → Prop) 2 1 := ⟨by rw [val2]; norm_num, val2⟩
private theorem val3 : Complex.Gamma 3 = 2 := by
  have := Complex.Gamma_ofReal 3; rw [Gamma.three] at this; exact_mod_cast this
private theorem v3 : (fun a b => Complex.Gamma a ≠ 0 ∧ Complex.Gamma a = b : ℂ → ℂ → Prop) 3 2 := ⟨by rw [val3]; norm_num, val3⟩
private theorem val4 : Complex.Gamma 4 = 6 := by
  have := Complex.Gamma_ofReal 4; rw [Gamma.four] at this; exact_mod_cast this
private theorem v4 : (fun a b => Complex.Gamma a ≠ 0 ∧ Complex.Gamma a = b : ℂ → ℂ → Prop) 4 6 := ⟨by rw [val4]; norm_num, val4⟩
private theorem no : ¬ Complex.Gamma 0 ≠ 0 := not_not.mpr Complex.Gamma_zero
private theorem minus : Complex.Gamma (-1) = 0 := by simpa using Complex.Gamma_neg_nat_eq_zero 1
private theorem up {n : ℕ} (h : 6 ≤ n) : ∃ m : ℕ, 7 ≤ m ∧ Complex.Gamma n = m := by
  obtain ⟨m, m7, e⟩ := Gamma.up h
  exact ⟨m, m7, by rw [← Complex.ofReal_natCast n, Complex.Gamma_ofReal, e]; push_cast; rfl⟩

theorem well_defined :
    PartialUnary.WellDefined (fun a b => Complex.Gamma a ≠ 0 ∧ Complex.Gamma a = b : ℂ → ℂ → Prop) :=
  wellDefined

theorem closed :
    ¬ PartialUnary.Closed (fun a b => Complex.Gamma a ≠ 0 ∧ Complex.Gamma a = b : ℂ → ℂ → Prop) :=
  not_closed no

theorem identity :
    ¬ PartialUnary.Identity (fun a b => Complex.Gamma a ≠ 0 ∧ Complex.Gamma a = b : ℂ → ℂ → Prop) :=
  not_identity no

theorem involutive :
    ¬ PartialUnary.Involutive (fun a b => Complex.Gamma a ≠ 0 ∧ Complex.Gamma a = b : ℂ → ℂ → Prop) :=
  not_involutive no

theorem has_fixed_point :
    PartialUnary.HasFixedPoint (fun a b => Complex.Gamma a ≠ 0 ∧ Complex.Gamma a = b : ℂ → ℂ → Prop) :=
  ⟨1, v1⟩

theorem anti_identity :
    ¬ PartialUnary.AntiIdentity (fun a b => Complex.Gamma a ≠ 0 ∧ Complex.Gamma a = b : ℂ → ℂ → Prop) :=
  not_antiIdentity v1

theorem constant :
    ¬ PartialUnary.Constant (fun a b => Complex.Gamma a ≠ 0 ∧ Complex.Gamma a = b : ℂ → ℂ → Prop) :=
  not_constant v1 (b := 0) fun h => no h.1

theorem idempotent :
    ¬ PartialUnary.Idempotent (fun a b => Complex.Gamma a ≠ 0 ∧ Complex.Gamma a = b : ℂ → ℂ → Prop) :=
  fun h => by
  -- Γ(Γ(4)) = Γ(6) = 5!, and Γ(4) = 6
  obtain ⟨x, ⟨_, k⟩, _, l⟩ := (h 4 6).mpr v4
  rw [val4] at k; subst k
  obtain ⟨m, m7, e⟩ := up (le_refl 6)
  have : m = 6 := by exact_mod_cast e.symm.trans l
  omega

theorem unipotent :
    ¬ PartialUnary.Unipotent (fun a b => Complex.Gamma a ≠ 0 ∧ Complex.Gamma a = b : ℂ → ℂ → Prop) :=
  not_unipotent v1 v1 no

theorem potent :
    ¬ PartialUnary.Potent (fun a b => Complex.Gamma a ≠ 0 ∧ Complex.Gamma a = b : ℂ → ℂ → Prop) :=
  fun h => by
  -- 4, 6, 120… never goes back down
  obtain ⟨n, h⟩ := h 4
  have far : ∀ n v, PartialUnary.Power (fun a b => Complex.Gamma a ≠ 0 ∧ Complex.Gamma a = b : ℂ → ℂ → Prop) 4 (n + 1) v → ∃ m : ℕ, 6 ≤ m ∧ v = m := fun n => by
    induction n with
    | zero => rintro v ⟨x, rfl, _, k⟩; exact ⟨6, le_rfl, by rw [← k, val4]; norm_num⟩
    | succ n ih =>
      rintro v ⟨y, k, _, l⟩
      obtain ⟨m, m6, rfl⟩ := ih y k
      obtain ⟨q, q7, e⟩ := up m6
      exact ⟨q, by omega, by rw [← l, e]⟩
  obtain ⟨y, k, _, l⟩ := (h 6).mpr v4
  obtain ⟨m, m6, rfl⟩ := far n y k
  obtain ⟨q, q7, e⟩ := up m6
  have : q = 6 := by exact_mod_cast e.symm.trans l
  omega

theorem injective :
    ¬ PartialUnary.Injective (fun a b => Complex.Gamma a ≠ 0 ∧ Complex.Gamma a = b : ℂ → ℂ → Prop) :=
  fun h => absurd (h 1 2 1 v1 v2) (by norm_num)

theorem surjective :
    ¬ PartialUnary.Surjective (fun a b => Complex.Gamma a ≠ 0 ∧ Complex.Gamma a = b : ℂ → ℂ → Prop) :=
  fun h => by obtain ⟨x, h, e⟩ := h 0; exact h e

theorem even :
    ¬ PartialUnary.Even (fun a b => Complex.Gamma a ≠ 0 ∧ Complex.Gamma a = b : ℂ → ℂ → Prop) :=
  not_even v1 fun h => h.1 minus

theorem odd :
    ¬ PartialUnary.Odd (fun a b => Complex.Gamma a ≠ 0 ∧ Complex.Gamma a = b : ℂ → ℂ → Prop) :=
  not_odd v1 fun h => h.1 minus

theorem periodic :
    ¬ PartialUnary.Periodic (fun a b => Complex.Gamma a ≠ 0 ∧ Complex.Gamma a = b : ℂ → ℂ → Prop) :=
  fun ⟨p, n, h⟩ => n <| by
  -- as Γ(0) is not defined, neither would be Γ(p) nor Γ(−p): both p and −p would be 0, −1, −2…
  have a : Complex.Gamma p = 0 := by
    by_contra k; exact no ((h 0 _).mpr (by rw [zero_add]; exact ⟨k, rfl⟩)).1
  have b : Complex.Gamma (-p) = 0 := by
    by_contra k
    have := ((h (-p) _).mp ⟨k, rfl⟩).1
    rw [neg_add_cancel] at this; exact no this
  obtain ⟨i, rfl⟩ := (Complex.Gamma_eq_zero_iff _).mp a
  obtain ⟨j, e⟩ := (Complex.Gamma_eq_zero_iff _).mp b
  rw [neg_neg] at e
  have : i + j = 0 := by
    have : ((i + j : ℕ) : ℂ) = 0 := by push_cast; rw [e]; ring
    exact_mod_cast this
  have : i = 0 := by omega
  simp [this]

theorem additive :
    ¬ PartialUnary.Additive (fun a b => Complex.Gamma a ≠ 0 ∧ Complex.Gamma a = b : ℂ → ℂ → Prop) :=
  not_additive v2 v2 fun ⟨_, h⟩ => by
  rw [show (2 + 2 : ℂ) = 4 by norm_num, val4] at h; norm_num at h

theorem multiplicative :
    ¬ PartialUnary.Multiplicative (fun a b => Complex.Gamma a ≠ 0 ∧ Complex.Gamma a = b : ℂ → ℂ → Prop) :=
  not_multiplicative v2 v2 fun ⟨_, h⟩ => by
  rw [show (2 * 2 : ℂ) = 4 by norm_num, val4] at h; norm_num at h

theorem continuous :
    PartialUnary.Continuous (fun a b => Complex.Gamma a ≠ 0 ∧ Complex.Gamma a = b : ℂ → ℂ → Prop) :=
  Gamma.complex_regular.continuous

theorem differentiable :
    PartialUnary.Differentiable (fun a b => Complex.Gamma a ≠ 0 ∧ Complex.Gamma a = b : ℂ → ℂ → Prop) :=
  Gamma.complex_regular.differentiable

theorem continuously_differentiable :
    PartialUnary.ContinuouslyDifferentiable (fun a b => Complex.Gamma a ≠ 0 ∧ Complex.Gamma a = b : ℂ → ℂ → Prop) :=
  Gamma.complex_regular.continuouslyDifferentiable

theorem smooth :
    PartialUnary.Smooth (fun a b => Complex.Gamma a ≠ 0 ∧ Complex.Gamma a = b : ℂ → ℂ → Prop) :=
  Gamma.complex_regular.smooth

theorem analytic :
    PartialUnary.Analytic (fun a b => Complex.Gamma a ≠ 0 ∧ Complex.Gamma a = b : ℂ → ℂ → Prop) :=
  Gamma.complex_regular.analytic

theorem has_unique_fixed_point :
    ¬ PartialUnary.HasUniqueFixedPoint (fun a b => Complex.Gamma a ≠ 0 ∧ Complex.Gamma a = b : ℂ → ℂ → Prop) :=
  FixedPoints.gamma_second.elim fun x ⟨n, h, e⟩ => Twice.two 1 (x : ℂ) v1
    ⟨by rw [Complex.Gamma_ofReal]; exact_mod_cast h, by rw [Complex.Gamma_ofReal, e]⟩ (by exact_mod_cast n.symm)

theorem eventually_periodic :
    ¬ PartialUnary.EventuallyPeriodic (fun a b => Complex.Gamma a ≠ 0 ∧ Complex.Gamma a = b : ℂ → ℂ → Prop) :=
  Orbits.gamma well_defined (Nat.cast : ℕ → ℂ) Nat.cast_injective fun n h => by
    have e : Complex.Gamma n = ((n - 1).factorial : ℕ) := by
      have := Complex.Gamma_ofReal n; rw [Orbits.gamma_up h] at this; exact_mod_cast this
    exact ⟨by rw [e]; exact_mod_cast (Nat.factorial_pos _).ne', e⟩

theorem exponential :
    ¬ PartialUnary.Exponential (fun a b => Complex.Gamma a ≠ 0 ∧ Complex.Gamma a = b : ℂ → ℂ → Prop) :=
  SumsProducts.partial_exponential v2 v2 fun h => by
    have h := h.2; rw [show (2 + 2 : ℂ) = 4 by norm_num, val4] at h; norm_num at h

theorem logarithmic :
    ¬ PartialUnary.Logarithmic (fun a b => Complex.Gamma a ≠ 0 ∧ Complex.Gamma a = b : ℂ → ℂ → Prop) :=
  SumsProducts.partial_logarithmic_one well_defined v1 one_ne_zero

theorem isometry :
    ¬ PartialUnary.Isometry (fun a b => Complex.Gamma a ≠ 0 ∧ Complex.Gamma a = b : ℂ → ℂ → Prop) :=
  Steepness.not_isometry_part (a := 1) (x := 1) ⟨by rw [Complex.Gamma_one]; exact one_ne_zero, Complex.Gamma_one⟩ (b := 2) (y := 1) (by
    have g : Complex.Gamma 2 = 1 := by rw [show (2 : ℂ) = ((1 : ℕ) : ℂ) + 1 by norm_num, Complex.Gamma_nat_eq_factorial]; norm_num
    exact ⟨by rw [g]; exact one_ne_zero, g⟩) (by rw [dist_self]; norm_num [Complex.dist_eq])

theorem uniformly_continuous :
    ¬ PartialUnary.UniformlyContinuous (fun a b => Complex.Gamma a ≠ 0 ∧ Complex.Gamma a = b : ℂ → ℂ → Prop) :=
  ComplexSlopes.gamma

theorem lipschitz :
    ¬ PartialUnary.Lipschitz (fun a b => Complex.Gamma a ≠ 0 ∧ Complex.Gamma a = b : ℂ → ℂ → Prop) :=
  fun h => uniformly_continuous (Steepness.uniform_part h)

theorem vertically_asymptotic :
    PartialUnary.VerticallyAsymptotic (fun a b => Complex.Gamma a ≠ 0 ∧ Complex.Gamma a = b : ℂ → ℂ → Prop) :=
  FarAway.pole 0 FarAway.cgamma_near FarAway.cgamma_up

theorem horizontally_asymptotic :
    ¬ PartialUnary.HorizontallyAsymptotic (fun a b => Complex.Gamma a ≠ 0 ∧ Complex.Gamma a = b : ℂ → ℂ → Prop) :=
  FarAway.not_horizontal_complex (FarAway.flees_on FarAway.self (fun n => n + 3) (fun n => (n + 2).factorial) (FarAway.away fun n => by rw [FarAway.size3]; linarith) (fun n => by
    rw [show (n : ℂ) + 3 = (n + 2 : ℕ) + 1 by push_cast; ring, Complex.Gamma_nat_eq_factorial]; exact ⟨by exact_mod_cast (Nat.factorial_pos _).ne', rfl⟩) fun n => by
    rw [Complex.norm_natCast]; exact_mod_cast (Nat.le_add_right n 2).trans (Nat.self_le_factorial _))

theorem obliquely_asymptotic :
    ¬ PartialUnary.ObliquelyAsymptotic (fun a b => Complex.Gamma a ≠ 0 ∧ Complex.Gamma a = b : ℂ → ℂ → Prop) :=
  FarAway.not_oblique_complex (FarAway.fast_on FarAway.self FarAway.complex_far (fun n => n + 3) (fun n => (n + 2).factorial) (FarAway.away fun n => by rw [FarAway.size3]; linarith) (fun n => by
    rw [show (n : ℂ) + 3 = (n + 2 : ℕ) + 1 by push_cast; ring, Complex.Gamma_nat_eq_factorial]; exact ⟨by exact_mod_cast (Nat.factorial_pos _).ne', rfl⟩) fun n => by
    rw [Complex.norm_natCast, FarAway.size3]; exact_mod_cast FarAway.gamma_big n)

end unary.complex.gamma
