import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Odbas.ComplexAsymptotes
import Odbas.ComplexOrbits
import Odbas.ComplexSlopes
import Odbas.FarAway
import Odbas.FixedPoints
import Odbas.Functions
import Odbas.NearMisses
import Odbas.Twice
import Proofs.unary.complex.ln

/-! (ℂ, exp) -/

namespace unary.complex.exp
open Odbas

private theorem e_ne : Complex.exp 1 ≠ 1 := fun h => by
  have : ((Real.exp 1 : ℝ) : ℂ) = 1 := by rw [Complex.ofReal_exp, Complex.ofReal_one]; exact h
  have : Real.exp 1 = 1 := by exact_mod_cast this
  exact (Real.one_lt_exp_iff.mpr one_pos).ne' this
private theorem e_ne_inv : Complex.exp 1 ≠ (Complex.exp 1)⁻¹ := fun h => by
  have h : ((Real.exp 1 : ℝ) : ℂ) = (((Real.exp 1)⁻¹ : ℝ) : ℂ) := by
    rw [Complex.ofReal_inv, Complex.ofReal_exp, Complex.ofReal_one]; exact h
  have g := Real.one_lt_exp_iff.mpr one_pos
  have := inv_lt_one_of_one_lt₀ g
  linarith [Complex.ofReal_injective h]

theorem closed : Odbas.Unary.Closed Complex.exp := fun _ => ⟨_, rfl⟩

theorem has_fixed_point : Odbas.Unary.HasFixedPoint Complex.exp := by
  obtain ⟨z, h, e⟩ := unary.complex.ln.has_fixed_point; exact ⟨z, by rw [← congrArg Complex.exp e, Complex.exp_log h]⟩

theorem identity : ¬ Odbas.Unary.Identity Complex.exp := fun h => by
  have := congrArg Complex.re (h 0); norm_num at this

theorem constant : ¬ Odbas.Unary.Constant Complex.exp :=
  fun h => e_ne ((h 1 0).trans Complex.exp_zero)

theorem idempotent : ¬ Odbas.Unary.Idempotent Complex.exp := fun h => by
  have := h 0; rw [Complex.exp_zero] at this; exact e_ne this

theorem unipotent : ¬ Odbas.Unary.Unipotent Complex.exp := fun h => by
  have := h 0 (Real.pi * Complex.I)
  rw [Complex.exp_zero, Complex.exp_pi_mul_I, Complex.exp_neg] at this
  exact e_ne_inv this

theorem potent : ¬ Odbas.Unary.Potent Complex.exp := fun h => by
  -- from 0: 1, e, e^e… is never 1 again
  have real : ∀ n, Unary.power Complex.exp 0 n = (Unary.power Real.exp 0 n : ℝ) := fun n => by
    induction n with
    | zero => rfl
    | succ n ih => exact (congrArg Complex.exp ih).trans (Complex.ofReal_exp _).symm
  have up : ∀ n, 0 ≤ Unary.power Real.exp 0 n := fun n => by
    cases n with
    | zero => exact le_rfl
    | succ n => exact (Real.exp_pos _).le
  obtain ⟨n, hn⟩ := h 0
  rw [real, Complex.exp_zero] at hn
  have h1 : Real.exp (Unary.power Real.exp 0 (n + 1)) = Real.exp 0 :=
    (Complex.ofReal_injective (hn.trans Complex.ofReal_one.symm)).trans Real.exp_zero.symm
  have h2 : (1 : ℝ) ≤ Unary.power Real.exp 0 (n + 1) := Real.one_le_exp (up n)
  linarith [Real.exp_injective h1]

theorem well_defined : Odbas.Unary.WellDefined Complex.exp := fun _ _ h => by rw [h]

theorem surjective : ¬ Odbas.Unary.Surjective Complex.exp := fun h => by
  obtain ⟨x, hx⟩ := h 0; exact Complex.exp_ne_zero x hx

theorem surjective_except : Unary.Except.Surjective Complex.exp 0 :=
  fun a h => ⟨Complex.log a, Complex.exp_log h⟩

theorem even : ¬ Odbas.Unary.Even Complex.exp := fun h => by
  have := h 1; rw [Complex.exp_neg] at this; exact e_ne_inv this.symm

theorem odd : ¬ Odbas.Unary.Odd Complex.exp := fun h => by have := h 0; norm_num at this

theorem periodic : Odbas.Unary.Periodic Complex.exp :=
  ⟨2 * Real.pi * Complex.I, by simp [Real.pi_ne_zero, Complex.I_ne_zero],
  Complex.exp_periodic⟩

theorem additive : ¬ Odbas.Unary.Additive Complex.exp := fun h => by
  have := congrArg Complex.re (h 0 0); norm_num at this

theorem multiplicative : ¬ Odbas.Unary.Multiplicative Complex.exp := fun h => by
  have := h 1 0; rw [mul_zero, Complex.exp_zero, mul_one] at this; exact e_ne this.symm

theorem analytic : Odbas.Unary.Analytic Complex.exp := fun _ => analyticAt_cexp

theorem has_unique_fixed_point : ¬ Unary.HasUniqueFixedPoint Complex.exp :=
  by
  obtain ⟨z, i, h, _⟩ := FixedPoints.log (c := 1) (by norm_num) (by norm_num)
  simp only [ComplexLogarithms.L, Complex.ofReal_one, div_one] at h
  have e : Complex.exp z = z := by conv_lhs => rw [← h.2, Complex.exp_log h.1]
  exact FixedPoints.conj (f := fun a b => Complex.exp a = b) e i (by
    have := congrArg (starRingEnd ℂ) e; rwa [← Complex.exp_conj] at this)

theorem eventually_periodic : ¬ Unary.EventuallyPeriodic Complex.exp :=
  Orbits.of_real (fun r => (Complex.ofReal_exp r).symm) Orbits.real_exp

theorem exponential : Unary.Exponential Complex.exp :=
  Complex.exp_add

theorem uniformly_continuous : ¬ Unary.UniformlyContinuous Complex.exp :=
  ComplexSlopes.exp

theorem vertically_asymptotic : ¬ Unary.VerticallyAsymptotic Complex.exp :=
  FarAway.continuous Complex.continuous_exp

theorem horizontally_asymptotic : ¬ Unary.HorizontallyAsymptotic Complex.exp :=
  FarAway.total_h (FarAway.periodic_complex (p := 2 * Real.pi * Complex.I) Complex.two_pi_I_ne_zero (fun a x => by simp only [PartialUnary.graph, FarAway.exp_turn])
    (Complex.exp_zero)
    (Complex.exp_pi_mul_I) (by norm_num))

theorem obliquely_asymptotic : ¬ Unary.ObliquelyAsymptotic Complex.exp :=
  FarAway.total_o (FarAway.periodic_complex_slant (p := 2 * Real.pi * Complex.I) Complex.two_pi_I_ne_zero (fun a x => by simp only [PartialUnary.graph, FarAway.exp_turn])
    (Complex.exp_zero))

end unary.complex.exp
