import Odbas.FixedPoints
import Odbas.HypercomplexExp

/-! exp and ln on ℍ, 𝕆 and 𝕊 have the same fixed points as on ℂ, and more: one in each slice. -/

namespace Odbas.Hypercomplex
open Domains PartialUnary
variable {A : Type*} [Hypercomplex A] (unit : ∃ i : A, i * i = -1)
include unit

/-- A complex number that is its own logarithm, and its conjugate. -/
private theorem pair : ∃ z : ℂ, z.im ≠ 0 ∧ (z ≠ 0 ∧ Complex.log z = z) ∧ star z ≠ 0 ∧ Complex.log (star z) = star z := by
  obtain ⟨z, n, h, k⟩ := FixedPoints.log (c := 1) (by norm_num) (by norm_num)
  simp only [ComplexLogarithms.L, Complex.ofReal_one, _root_.div_one] at h k
  exact ⟨z, n, h, k⟩

theorem Exp.not_hasUniqueFixedPoint : ¬ Unary.HasUniqueFixedPoint (exp : A → A) := by
  obtain ⟨i, hi⟩ := unit
  obtain ⟨z, n, ⟨z0, e⟩, w0, g⟩ := pair ⟨i, hi⟩
  refine Twice.two (slice i z) (slice i (star z)) ?_ ?_ fun h => n ?_
  · show exp _ = _
    rw [exp_slice hi]; conv_lhs => rw [← e, Complex.exp_log z0]
  · show exp _ = _
    rw [exp_slice hi]; conv_lhs => rw [← g, Complex.exp_log w0]
  · have := congrArg Complex.im (slice_injective hi h); simp at this; linarith

theorem Log.not_hasUniqueFixedPoint : ¬ HasUniqueFixedPoint (on HasLog (log : A → A)) := by
  obtain ⟨i, hi⟩ := unit
  obtain ⟨z, n, a, b⟩ := pair ⟨i, hi⟩
  have all (z : ℂ) (im : z.im ≠ 0) (h : z ≠ 0 ∧ Complex.log z = z) : on HasLog (log : A → A) (slice i z) (slice i z) := by
    refine ⟨⟨(slice_ne hi).mpr h.1, fun r _ k => ?_⟩, ?_⟩
    · rw [← slice_real i] at k; exact im (by rw [slice_injective hi k, Complex.ofReal_im])
    · rw [log, extend_slice hi (Complex.log_conj z fun h => im (Complex.arg_eq_pi_iff.mp h).2), h.2]
  refine Twice.two (slice i z) (slice i (star z)) (all z n a) (all _ (by simpa using n) b) fun h => n ?_
  have := congrArg Complex.im (slice_injective hi h); simp at this; linarith

end Odbas.Hypercomplex
