import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Odbas.ComplexAsymptotes
import Odbas.ComplexLogarithms
import Odbas.ComplexOrbits
import Odbas.ComplexRoots
import Odbas.ComplexSlopes
import Odbas.Domains
import Odbas.FarAway
import Odbas.FixedPoints
import Odbas.NearMisses
import Odbas.Steepness
import Odbas.SumsProducts
import Odbas.Twice

/-! (ℂ, ln) -/

namespace unary.complex.ln
open Odbas Odbas.Domains Odbas.ComplexRoots Complex

private theorem one : (fun a b => a ≠ 0 ∧ Complex.log a = b : ℂ → ℂ → Prop) 1 0 := ⟨one_ne_zero, log_one⟩
private theorem minus : (fun a b => a ≠ 0 ∧ Complex.log a = b : ℂ → ℂ → Prop) (-1) (Real.pi * I) := ⟨by norm_num, log_neg_one⟩
private theorem e : (fun a b => a ≠ 0 ∧ Complex.log a = b : ℂ → ℂ → Prop) (exp 1) 1 := ⟨exp_ne_zero _, by
  rw [log_exp] <;> simp <;> linarith [Real.pi_pos]⟩
private theorem no : ¬ (0 : ℂ) ≠ 0 := not_not.mpr rfl
private theorem injective' : PartialUnary.Injective (fun a b => a ≠ 0 ∧ Complex.log a = b : ℂ → ℂ → Prop) := fun a b x ⟨h, k⟩ ⟨l, m⟩ => by
  rw [← exp_log h, ← exp_log l, k, m]
private theorem fixed : ∃ z, (fun a b => a ≠ 0 ∧ Complex.log a = b : ℂ → ℂ → Prop) z z := by
  simpa using ComplexLogarithms.fixed (c := 1) (by norm_num) (by norm_num)

theorem well_defined :
    PartialUnary.WellDefined (fun a b => a ≠ 0 ∧ Complex.log a = b : ℂ → ℂ → Prop) := wellDefined

theorem closed : ¬ PartialUnary.Closed (fun a b => a ≠ 0 ∧ Complex.log a = b : ℂ → ℂ → Prop) :=
  not_closed no

theorem closed_except :
    PartialUnary.Except.Closed (fun a b => a ≠ 0 ∧ Complex.log a = b : ℂ → ℂ → Prop) 0 :=
  fun a h => ⟨_, h, rfl⟩

theorem identity : ¬ PartialUnary.Identity (fun a b => a ≠ 0 ∧ Complex.log a = b : ℂ → ℂ → Prop) :=
  not_identity no

theorem involutive :
    ¬ PartialUnary.Involutive (fun a b => a ≠ 0 ∧ Complex.log a = b : ℂ → ℂ → Prop) :=
  not_involutive no

theorem has_fixed_point :
    PartialUnary.HasFixedPoint (fun a b => a ≠ 0 ∧ Complex.log a = b : ℂ → ℂ → Prop) := fixed

theorem anti_identity :
    ¬ PartialUnary.AntiIdentity (fun a b => a ≠ 0 ∧ Complex.log a = b : ℂ → ℂ → Prop) :=
  fun h => by obtain ⟨z, k⟩ := fixed; exact h z k

theorem constant : ¬ PartialUnary.Constant (fun a b => a ≠ 0 ∧ Complex.log a = b : ℂ → ℂ → Prop) :=
  not_constant one (b := 0) fun h => no h.1

theorem idempotent :
    ¬ PartialUnary.Idempotent (fun a b => a ≠ 0 ∧ Complex.log a = b : ℂ → ℂ → Prop) :=
  not_idempotent one fun h => no h.1

theorem unipotent :
    ¬ PartialUnary.Unipotent (fun a b => a ≠ 0 ∧ Complex.log a = b : ℂ → ℂ → Prop) :=
  not_unipotent e one no

theorem potent : ¬ PartialUnary.Potent (fun a b => a ≠ 0 ∧ Complex.log a = b : ℂ → ℂ → Prop) :=
  not_potent one no

theorem injective : PartialUnary.Injective (fun a b => a ≠ 0 ∧ Complex.log a = b : ℂ → ℂ → Prop) :=
  injective'

theorem surjective :
    ¬ PartialUnary.Surjective (fun a b => a ≠ 0 ∧ Complex.log a = b : ℂ → ℂ → Prop) := fun h => by
  -- the imaginary part is at most π
  obtain ⟨x, _, h⟩ := h (4 * I)
  have := congrArg im h; rw [log_im] at this
  simp at this; linarith [arg_le_pi x, Real.pi_lt_four]

theorem even : ¬ PartialUnary.Even (fun a b => a ≠ 0 ∧ Complex.log a = b : ℂ → ℂ → Prop) :=
  not_even one fun h => by
  have := minus.2.symm.trans h.2; simp [Real.pi_ne_zero] at this

theorem odd : ¬ PartialUnary.Odd (fun a b => a ≠ 0 ∧ Complex.log a = b : ℂ → ℂ → Prop) :=
  not_odd one fun h => by
  have := minus.2.symm.trans h.2; simp [Real.pi_ne_zero] at this

theorem periodic : ¬ PartialUnary.Periodic (fun a b => a ≠ 0 ∧ Complex.log a = b : ℂ → ℂ → Prop) :=
  not_periodic injective' one

theorem additive : ¬ PartialUnary.Additive (fun a b => a ≠ 0 ∧ Complex.log a = b : ℂ → ℂ → Prop) :=
  not_additive one one fun ⟨_, h⟩ => by
  have := injective' (1 + 1) 1 0 ⟨by norm_num, by rwa [add_zero] at h⟩ one; norm_num at this

theorem multiplicative :
    ¬ PartialUnary.Multiplicative (fun a b => a ≠ 0 ∧ Complex.log a = b : ℂ → ℂ → Prop) :=
  not_multiplicative e e fun h => by
  -- ln(e × e) is 2
  have := injective' _ _ _ h ⟨e.1, e.2.trans (mul_one 1).symm⟩
  exact exp_ne_zero 1 (by
    have : exp 1 * (exp 1 - 1) = 0 := by linear_combination this
    rcases mul_eq_zero.mp this with h | h
    · exact h
    · exact absurd (e.2.symm.trans ((congrArg log (sub_eq_zero.mp h)).trans log_one)) one_ne_zero)

theorem continuous :
    ¬ PartialUnary.Continuous (fun a b => a ≠ 0 ∧ Complex.log a = b : ℂ → ℂ → Prop) :=
  fun ⟨g, e, c⟩ => log_jumps <| by
  rw [domain_eq] at c
  exact c.congr fun a h => (e a _ ⟨h, rfl⟩).symm

theorem differentiable :
    ¬ PartialUnary.Differentiable (fun a b => a ≠ 0 ∧ Complex.log a = b : ℂ → ℂ → Prop) :=
  fun ⟨g, e, c⟩ => log_jumps <| by
  rw [domain_eq] at c
  exact c.continuousOn.congr fun a h => (e a _ ⟨h, rfl⟩).symm

theorem continuously_differentiable :
    ¬ PartialUnary.ContinuouslyDifferentiable (fun a b => a ≠ 0 ∧ Complex.log a = b : ℂ → ℂ → Prop) :=
  fun ⟨g, e, c⟩ => continuous ⟨g, e, c.continuousOn⟩

theorem smooth :
    ¬ PartialUnary.Smooth (fun a b => a ≠ 0 ∧ Complex.log a = b : ℂ → ℂ → Prop) :=
  fun ⟨g, e, c⟩ => continuous ⟨g, e, c.continuousOn⟩

theorem analytic :
    ¬ PartialUnary.Analytic (fun a b => a ≠ 0 ∧ Complex.log a = b : ℂ → ℂ → Prop) :=
  fun ⟨g, e, c⟩ => continuous ⟨g, e, c.continuousOn⟩

theorem has_unique_fixed_point :
    ¬ PartialUnary.HasUniqueFixedPoint (fun a b => a ≠ 0 ∧ Complex.log a = b : ℂ → ℂ → Prop) :=
  by
  obtain ⟨z, i, h, k⟩ := FixedPoints.log (c := 1) (by norm_num) (by norm_num)
  simp only [ComplexLogarithms.L, Complex.ofReal_one, div_one] at h k
  exact FixedPoints.conj (f := fun a b => a ≠ 0 ∧ Complex.log a = b) h i k

theorem eventually_periodic :
    ¬ PartialUnary.EventuallyPeriodic (fun a b => a ≠ 0 ∧ Complex.log a = b : ℂ → ℂ → Prop) :=
  by
  obtain ⟨x, h, inj⟩ := Orbits.log_orbit (k := 1) (b := Complex.exp 1) ⟨⟨1, by simp, by norm_num, by norm_num⟩, by
    rw [Complex.log_exp] <;> simp [Real.pi_pos.le, Real.pi_pos], Complex.exp_ne_zero 1, fun e => by
    rw [← Complex.ofReal_one, ← Complex.ofReal_exp, Complex.ofReal_inj] at e; linarith [Real.add_one_lt_exp (one_ne_zero (α := ℝ))]⟩
  exact Orbits.partial well_defined x (fun n => ⟨(h n).2.1, by rw [← (h n).2.2, div_one]⟩) inj

theorem exponential :
    ¬ PartialUnary.Exponential (fun a b => a ≠ 0 ∧ Complex.log a = b : ℂ → ℂ → Prop) :=
  SumsProducts.partial_exponential one one fun h => by rw [mul_zero] at h; have := injective' _ _ _ h one; norm_num at this

theorem logarithmic :
    ¬ PartialUnary.Logarithmic (fun a b => a ≠ 0 ∧ Complex.log a = b : ℂ → ℂ → Prop) :=
  SumsProducts.partial_logarithmic minus minus fun h => by
    have := h.2; rw [neg_mul_neg, one_mul, Complex.log_one] at this
    exact mul_ne_zero (by exact_mod_cast Real.pi_ne_zero) Complex.I_ne_zero (add_self_eq_zero.mp this.symm)

theorem isometry : ¬ PartialUnary.Isometry (fun a b => a ≠ 0 ∧ Complex.log a = b : ℂ → ℂ → Prop) :=
  Steepness.not_isometry_part (a := Real.exp 2) (x := 2) ⟨by exact_mod_cast (Real.exp_pos 2).ne', by rw [← Complex.ofReal_log (Real.exp_pos 2).le, Real.log_exp]; norm_num⟩ (b := 1) (y := 0) ⟨one_ne_zero, Complex.log_one⟩ (by
    have := Real.add_one_lt_exp (show (2 : ℝ) ≠ 0 by norm_num)
    have e : dist ((Real.exp 2 : ℝ) : ℂ) 1 = Real.exp 2 - 1 := by
      rw [Complex.dist_eq, show ((Real.exp 2 : ℝ) : ℂ) - 1 = ((Real.exp 2 - 1 : ℝ) : ℂ) by push_cast; ring, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
    rw [e]; norm_num [Complex.dist_eq]; intro; linarith)

theorem uniformly_continuous :
    ¬ PartialUnary.UniformlyContinuous (fun a b => a ≠ 0 ∧ Complex.log a = b : ℂ → ℂ → Prop) :=
  ComplexSlopes.ln

theorem lipschitz : ¬ PartialUnary.Lipschitz (fun a b => a ≠ 0 ∧ Complex.log a = b : ℂ → ℂ → Prop) :=
  fun h => uniformly_continuous (Steepness.uniform_part h)

theorem vertically_asymptotic :
    PartialUnary.VerticallyAsymptotic (fun a b => a ≠ 0 ∧ Complex.log a = b : ℂ → ℂ → Prop) :=
  FarAway.pole 0 FarAway.not_zero FarAway.ln_up

theorem horizontally_asymptotic :
    ¬ PartialUnary.HorizontallyAsymptotic (fun a b => a ≠ 0 ∧ Complex.log a = b : ℂ → ℂ → Prop) :=
  FarAway.not_horizontal_complex (FarAway.flees_on FarAway.self (fun n => Complex.exp (2 * n : ℝ)) (fun n => (2 * n : ℝ)) (FarAway.away fun n => by rw [← Complex.ofReal_exp, Complex.norm_real]; exact (FarAway.exp_up n).trans (le_abs_self _)) (fun n => ⟨Complex.exp_ne_zero _, by rw [← Complex.ofReal_exp, ← Complex.ofReal_log (Real.exp_pos _).le, Real.log_exp]⟩) fun n => by rw [Complex.norm_real]; exact (FarAway.twice n).trans (le_abs_self _))

theorem obliquely_asymptotic :
    ¬ PartialUnary.ObliquelyAsymptotic (fun a b => a ≠ 0 ∧ Complex.log a = b : ℂ → ℂ → Prop) :=
  FarAway.not_oblique_complex (FarAway.slow_on FarAway.self FarAway.complex_far (fun n => Complex.exp (2 * n : ℝ)) (fun n => (2 * n : ℝ)) (FarAway.away fun n => by rw [← Complex.ofReal_exp, Complex.norm_real]; exact (FarAway.exp_up n).trans (le_abs_self _)) (fun n => ⟨Complex.exp_ne_zero _, by rw [← Complex.ofReal_exp, ← Complex.ofReal_log (Real.exp_pos _).le, Real.log_exp]⟩) fun n => by
    rw [← Complex.ofReal_exp, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * n)]
    exact (FarAway.exp_big n).trans (le_abs_self _))

end unary.complex.ln
