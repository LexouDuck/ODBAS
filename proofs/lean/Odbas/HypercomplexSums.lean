import Mathlib.NumberTheory.Real.Irrational
import Odbas.HypercomplexExp
import Odbas.SumsProducts

/-! exp turns sums into products on ℂ, but not on ℍ, 𝕆 and 𝕊, where the order matters. -/

namespace Odbas.Hypercomplex
open Domains
variable {A : Type*} [Hypercomplex A]

/-- exp(π i) and exp(π j) are both −1, whose product is 1. But π i + π j is as long as π √2, which is not a
number of whole turns, so that its exponential is not 1. -/
theorem Exp.not_exponential {i j : A} (hi : i * i = -1) (hj : j * j = -1) (h : i * j + j * i = 0) :
    ¬ Unary.Exponential (exp : A → A) := fun k => by
  have s : (√2 : ℝ) * √2 = 2 := Real.mul_self_sqrt zero_le_two
  have s0 : (√2 : ℝ) ≠ 0 := by positivity
  let u : A := (√2)⁻¹ • (i + j)
  have hu : u * u = -1 := by
    show ((√2)⁻¹ • (i + j)) * ((√2)⁻¹ • (i + j)) = -1
    have e : (i + j) * (i + j) = (2 : ℝ) • (-1 : A) := by
      rw [add_mul, mul_add, mul_add, hi, hj, show -1 + i * j + (j * i + -1) = (i * j + j * i) + (-1 + -1) by abel, h, zero_add, two_smul]
    rw [scale_left, scale_right, e, smul_smul, smul_smul, ← _root_.mul_inv, s, inv_mul_cancel₀ two_ne_zero, one_smul]
  have pi {v : A} (hv : v * v = -1) : exp (slice v (Real.pi * Complex.I)) = -1 := by
    rw [exp_slice hv, Complex.exp_pi_mul_I, slice_neg, slice_one]
  have e : slice i (Real.pi * Complex.I) + slice j (Real.pi * Complex.I) = slice u ((Real.pi * √2 : ℝ) * Complex.I) := by
    simp only [slice, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, zero_mul,
      sub_zero, zero_smul, mul_one, add_zero, zero_add, u, smul_smul, mul_assoc, _root_.mul_inv_cancel₀ s0, smul_add]
  have k := k (slice i (Real.pi * Complex.I)) (slice j (Real.pi * Complex.I))
  rw [pi hi, pi hj, e, exp_slice hu, neg_mul_neg, one_mul, ← slice_one u] at k
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp (slice_injective hu k)
  have hn := congrArg Complex.im hn
  simp at hn
  have : √2 = ((2 * n : ℤ) : ℝ) := by
    push_cast; exact mul_left_cancel₀ Real.pi_ne_zero (by linarith)
  exact irrational_sqrt_two ⟨(2 * n : ℤ), by rw [this]; push_cast; rfl⟩

/-- i has a logarithm, but i × i = −1 has none. -/
theorem Log.not_logarithmic (unit : ∃ i : A, i * i = -1) : ¬ PartialUnary.Logarithmic (on HasLog (log : A → A)) := by
  obtain ⟨i, hi⟩ := unit
  have n : i ≠ 0 := fun h => by rw [h, mul_zero] at hi; exact Log.one_ne ⟨i, by rw [h, mul_zero, hi]⟩ (neg_eq_zero.mp hi.symm)
  have d : HasLog i := ⟨n, fun r _ => not_real hi r⟩
  exact SumsProducts.partial_logarithmic (value d) (value d) fun h => Log.minus (hi ▸ h.1)

end Odbas.Hypercomplex
