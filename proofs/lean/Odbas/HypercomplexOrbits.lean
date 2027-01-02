import Odbas.ComplexOrbits
import Odbas.HypercomplexExp
import Odbas.HypercomplexRoots

/-! Which functions on ℍ, 𝕆 and 𝕊 are eventually periodic. -/

namespace Odbas.Orbits
open Domains

open Hypercomplex
variable {A : Type*} [Hypercomplex A]
theorem hyper_powers {f : A → A} {n : ℕ} (p : Power f n) (n2 : 2 ≤ n) : ¬ Unary.EventuallyPeriodic f := by
  obtain ⟨i, hi⟩ := p.unit
  refine part (fun r : ℝ => r • (1 : A)) (fun _ _ h => real_injective h) (fun r => ?_) (powers (K := ℝ) n2)
  have := p.same hi r
  rwa [slice_real, ← Complex.ofReal_pow, slice_real] at this
theorem hyper_exp (unit : ∃ i : A, i * i = -1) : ¬ Unary.EventuallyPeriodic (Hypercomplex.exp : A → A) := by
  obtain ⟨i, hi⟩ := unit
  refine part (fun r : ℝ => r • (1 : A)) (fun _ _ h => real_injective h) (fun r => ?_) real_exp
  have := exp_slice hi r
  rwa [slice_real, ← Complex.ofReal_exp, slice_real] at this
theorem hyper_roots {f : A → A} {n : ℕ} (p : Power f n) (n2 : 2 ≤ n) :
    ¬ PartialUnary.EventuallyPeriodic (on NotNegative (root n : A → A)) := by
  obtain ⟨x, h, inj⟩ := root_down n2
  exact «partial» wellDefined (fun k => x k • (1 : A)) (fun k => by
    have := Roots.real p (show 0 ≤ x (k + 1) by linarith [(h (k + 1)).1]); rwa [← (h k).2] at this) fun _ _ e => inj (real_injective e)
theorem hyper_log (unit : ∃ i : A, i * i = -1) : ¬ PartialUnary.EventuallyPeriodic (on HasLog (Hypercomplex.log : A → A)) := by
  obtain ⟨i, hi⟩ := unit
  obtain ⟨x, h, inj⟩ := log_orbit (k := 1) (b := Complex.exp 1) ⟨⟨1, by simp, by norm_num, by norm_num⟩, by
    rw [Complex.log_exp] <;> simp [Real.pi_pos.le, Real.pi_pos], Complex.exp_ne_zero 1, fun e => by
    rw [← Complex.ofReal_one, ← Complex.ofReal_exp, Complex.ofReal_inj] at e; linarith [Real.add_one_lt_exp (one_ne_zero (α := ℝ))]⟩
  refine «partial» wellDefined (fun n => slice i (x n)) (fun n => ?_) fun _ _ e => inj (slice_injective hi e)
  obtain ⟨im, n0, e⟩ := h n
  refine ⟨⟨(slice_ne hi).mpr n0, fun r _ k => ?_⟩, ?_⟩
  · rw [← slice_real i] at k; exact im (by rw [slice_injective hi k, Complex.ofReal_im])
  · rw [Hypercomplex.log, extend_slice hi (Complex.log_conj (x n) fun h => im (Complex.arg_eq_pi_iff.mp h).2), ← e, _root_.div_one]

end Odbas.Orbits
