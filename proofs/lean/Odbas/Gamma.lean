import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Real.Pi.Irrational
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Odbas.Domains

/-! The Γ function. It is not defined at 0, −1, −2… There Mathlib says that it is 0, a value that Γ
never has otherwise: so Γ(a) is defined when it is not 0. -/

namespace Odbas.Gamma
open Domains PartialUnary

/-! ### Values -/

theorem one : Real.Gamma 1 = 1 := Real.Gamma_one
theorem two : Real.Gamma 2 = 1 := by
  rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.Gamma_add_one one_ne_zero, one, one_mul]
theorem three : Real.Gamma 3 = 2 := by
  rw [show (3 : ℝ) = 2 + 1 by norm_num, Real.Gamma_add_one two_ne_zero, two, mul_one]
theorem four : Real.Gamma 4 = 6 := by
  rw [show (4 : ℝ) = 3 + 1 by norm_num, Real.Gamma_add_one three_ne_zero, three]; norm_num
theorem three_halves : Real.Gamma (3 / 2) = √Real.pi / 2 := by
  rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]; ring
theorem minus_one : Real.Gamma (-1) = 0 := by simpa using Real.Gamma_neg_nat_eq_zero 1
/-- From 6 on, Γ goes up: it never comes back to 6. -/
theorem up {n : ℕ} (h : 6 ≤ n) : ∃ m : ℕ, 7 ≤ m ∧ Real.Gamma n = m := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  refine ⟨k.factorial, ?_, by push_cast; exact Real.Gamma_nat_eq_factorial k⟩
  exact (by decide : 7 ≤ Nat.factorial 5).trans (Nat.factorial_le (by omega))
/-- √π is not rational, as π is not. -/
theorem sqrt_pi (q : ℚ) : √Real.pi / 2 ≠ q := fun h => irrational_pi ⟨(2 * q) ^ 2, by
  have : √Real.pi = 2 * q := by linarith
  push_cast; rw [← this, Real.sq_sqrt Real.pi_pos.le]⟩

/-! ### On ℝ -/

/-- Γ is analytic on ℂ, as a differentiable function there always is, and so on ℝ. -/
theorem complex_regular : Regular (fun a : ℂ => Complex.Gamma a ≠ 0) Complex.Gamma := ⟨fun a h => by
  have not_pole {a : ℂ} (h : Complex.Gamma a ≠ 0) (m : ℕ) : a ≠ -m := fun e =>
    h (Complex.Gamma_eq_zero_iff a |>.mpr ⟨m, e⟩)
  have near : ∀ᶠ z in nhds a, Complex.Gamma z ≠ 0 :=
    (Complex.continuousAt_Gamma a (not_pole h)).eventually_ne h
  have : AnalyticAt ℂ Complex.Gamma a := DifferentiableOn.analyticAt (s := {z | Complex.Gamma z ≠ 0})
    (fun z k => (Complex.differentiableAt_Gamma z (not_pole k)).differentiableWithinAt) near
  exact this.contDiffAt⟩
theorem regular : Regular (fun a : ℝ => Real.Gamma a ≠ 0) Real.Gamma := ⟨fun a h => by
  have := (complex_regular.at' (a : ℂ) (by rw [Complex.Gamma_ofReal]; exact_mod_cast h)).real_of_complex
  exact this.congr_of_eventuallyEq (.of_forall fun x => by
    show _ = (Complex.Gamma x).re; rw [Complex.Gamma_ofReal, Complex.ofReal_re])⟩
/-- If Γ were increasing, Γ(1/2) = 2 × Γ(3/2) would be above 2 × Γ(1) = 2. -/
theorem half : 1 < Real.Gamma (1 / 2) := by
  rw [Real.Gamma_one_half_eq, Real.lt_sqrt zero_le_one]; linarith [Real.pi_gt_three]
theorem half_half : Real.Gamma (1 / 2 + 1) = 1 / 2 * Real.Gamma (1 / 2) :=
  Real.Gamma_add_one (by norm_num)

end Odbas.Gamma
