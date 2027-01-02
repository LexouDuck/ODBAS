import Odbas.Artin
import Odbas.Octonions

/-! `a⁻¹ × (a × b) = b`, for the octonions, where × is not associative. -/

namespace Odbas.Octonion
open Hypercomplex

theorem gap_inv_left (a b : Octonion) : gap a⁻¹ a b = 0 := by
  rw [Hypercomplex.inv_eq, gap_smul₁, star_eq, sub_eq_add_neg, gap_add₁, gap_smul₁, gap_one₁, ← neg_one_smul ℝ a, gap_smul₁, gap,
    show a * a * b = a * (a * b) from leftAlternative a b, sub_self, smul_zero, smul_zero, add_zero, smul_zero]
theorem gap_inv_right (a b : Octonion) : gap b a a⁻¹ = 0 := by
  rw [Hypercomplex.inv_eq, gap_smul₃, star_eq, sub_eq_add_neg, gap_add₃, gap_smul₃, gap_one₃, ← neg_one_smul ℝ a, gap_smul₃, gap,
    show b * a * a = b * (a * a) from rightAlternative a b, sub_self, smul_zero, smul_zero, add_zero, smul_zero]
theorem inv_left {a : Octonion} (h : a ≠ 0) (b : Octonion) : a⁻¹ * (a * b) = b := by
  rw [← sub_eq_zero.mp (gap_inv_left a b), Hypercomplex.inv_mul h, one_mul]
theorem inv_right {a : Octonion} (h : a ≠ 0) (b : Octonion) : b * a * a⁻¹ = b := by
  rw [sub_eq_zero.mp (gap_inv_right a b), Hypercomplex.mul_inv h, mul_one]

end Odbas.Octonion
