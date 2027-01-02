import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Odbas.Slopes

/-! How steep the usual functions on ℂ are: along the real line, or along the imaginary one, they are
like functions on ℝ. -/

namespace Odbas.ComplexSlopes
open Steepness

theorem real (a b : ℝ) : dist (a : ℂ) (b : ℂ) = dist a b := Complex.isometry_ofReal.dist_eq a b
theorem imaginary (a b : ℝ) : dist (a * Complex.I) (b * Complex.I) = dist a b := by
  rw [Complex.dist_eq, ← sub_mul, norm_mul, Complex.norm_I, mul_one, ← Complex.dist_eq, real]

theorem abs : Unary.Lipschitz fun z : ℂ => (‖z‖ : ℂ) := lipschitz 1 zero_le_one fun a b => by
  rw [real, one_mul, Real.dist_eq, Complex.dist_eq]; exact abs_norm_sub_norm_le a b
theorem re : Unary.Lipschitz fun z : ℂ => (z.re : ℂ) := lipschitz 1 zero_le_one fun a b => by
  rw [real, one_mul, Real.dist_eq, Complex.dist_eq, ← Complex.sub_re]; exact Complex.abs_re_le_norm _
theorem im : Unary.Lipschitz fun z : ℂ => (z.im : ℂ) := lipschitz 1 zero_le_one fun a b => by
  rw [real, one_mul, Real.dist_eq, Complex.dist_eq, ← Complex.sub_im]; exact Complex.abs_im_le_norm _

theorem square : ¬ Unary.UniformlyContinuous fun z : ℂ => z ^ 2 := through_total real real (fun a => by push_cast; rfl) Slopes.square
theorem cube : ¬ Unary.UniformlyContinuous fun z : ℂ => z ^ 3 := through_total real real (fun a => by push_cast; rfl) Slopes.cube
theorem fourth_power : ¬ Unary.UniformlyContinuous fun z : ℂ => z ^ 4 := through_total real real (fun a => by push_cast; rfl) Slopes.fourth_power
theorem exp : ¬ Unary.UniformlyContinuous Complex.exp := through_total real real (fun a => (Complex.ofReal_exp a).symm) Slopes.exp
theorem exp2 : ¬ Unary.UniformlyContinuous fun z : ℂ => (2 : ℂ) ^ z := through_total real real (fun a => by
  rw [Complex.ofReal_cpow zero_le_two]; norm_num) Slopes.exp2
theorem sinh : ¬ Unary.UniformlyContinuous Complex.sinh := through_total real real (fun a => (Complex.ofReal_sinh a).symm) Slopes.sinh
theorem cosh : ¬ Unary.UniformlyContinuous Complex.cosh := through_total real real (fun a => (Complex.ofReal_cosh a).symm) Slopes.cosh
theorem sin : ¬ Unary.UniformlyContinuous Complex.sin := through_total imaginary imaginary (fun a => by
  rw [Complex.sin_mul_I, Complex.ofReal_sinh]) Slopes.sinh
theorem cos : ¬ Unary.UniformlyContinuous Complex.cos := through_total imaginary real (fun a => by
  rw [Complex.cos_mul_I, Complex.ofReal_cosh]) Slopes.cosh

theorem inv : ¬ PartialUnary.UniformlyContinuous fun a b : ℂ => a ≠ 0 ∧ a⁻¹ = b :=
  through real real (fun a x h => ⟨by exact_mod_cast h.1, by rw [← h.2]; push_cast; rfl⟩) Slopes.inv
theorem ln : ¬ PartialUnary.UniformlyContinuous fun a b : ℂ => a ≠ 0 ∧ Complex.log a = b :=
  through real real (fun a x h => ⟨by exact_mod_cast h.1.ne', by rw [← h.2, Complex.ofReal_log h.1.le]⟩) Slopes.ln
theorem log2 : ¬ PartialUnary.UniformlyContinuous fun a b : ℂ => a ≠ 0 ∧ Complex.log a / Complex.log 2 = b :=
  through real real (fun a x h => ⟨by exact_mod_cast h.1.ne', by
    rw [← h.2, Real.logb, Complex.ofReal_div, Complex.ofReal_log h.1.le, Complex.ofReal_log zero_le_two]; norm_num⟩) (Slopes.log one_lt_two)
theorem log10 : ¬ PartialUnary.UniformlyContinuous fun a b : ℂ => a ≠ 0 ∧ Complex.log a / Complex.log 10 = b :=
  through real real (fun a x h => ⟨by exact_mod_cast h.1.ne', by
    rw [← h.2, Real.logb, Complex.ofReal_div, Complex.ofReal_log h.1.le, Complex.ofReal_log (by norm_num)]; norm_num⟩) (Slopes.log (show (1 : ℝ) < 10 by norm_num))
theorem gamma : ¬ PartialUnary.UniformlyContinuous fun a b : ℂ => Complex.Gamma a ≠ 0 ∧ Complex.Gamma a = b :=
  through real real (fun a x h => ⟨by rw [Complex.Gamma_ofReal]; exact_mod_cast h.1, by rw [Complex.Gamma_ofReal, h.2]⟩) Slopes.gamma
theorem tan : ¬ PartialUnary.UniformlyContinuous fun a b : ℂ => Complex.cos a ≠ 0 ∧ Complex.tan a = b :=
  through real real (fun a x h => ⟨by rw [← Complex.ofReal_cos]; exact_mod_cast h.1, by rw [← Complex.ofReal_tan, h.2]⟩) Slopes.tan
theorem tanh : ¬ PartialUnary.UniformlyContinuous fun a b : ℂ => Complex.cosh a ≠ 0 ∧ Complex.tanh a = b :=
  through imaginary imaginary (fun a x h => ⟨by rw [Complex.cosh_mul_I, ← Complex.ofReal_cos]; exact_mod_cast h.1, by
    rw [Complex.tanh_mul_I, ← Complex.ofReal_tan, h.2]⟩) Slopes.tan

end Odbas.ComplexSlopes
