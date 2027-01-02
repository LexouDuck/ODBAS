import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ComplexDeriv
import Odbas.RealAsymptotes

/-! Where the functions of ℂ go, far away and near the numbers where they are not defined. -/

namespace Odbas.FarAway
open Filter Topology Bornology PartialUnary

theorem size (n : ℕ) : ‖(n + 1 : ℂ)‖ = n + 1 := by rw [show (n + 1 : ℂ) = (n + 1 : ℕ) by push_cast; rfl, Complex.norm_natCast]; push_cast; rfl
theorem size3 (n : ℕ) : ‖(n + 3 : ℂ)‖ = n + 3 := by rw [show (n + 3 : ℂ) = (n + 3 : ℕ) by push_cast; rfl, Complex.norm_natCast]; push_cast; rfl
theorem inv_small_complex (n : ℕ) : (n : ℝ) * ‖((n + 1 : ℂ))⁻¹‖ ≤ ‖(n + 1 : ℂ)‖ := by
  rw [norm_inv, size]; have := inv_small n; rwa [norm_inv, Real.norm_of_nonneg (by positivity)] at this

/-! ### z/|z| -/

theorem sign_range (a : ℂ) : dist (a / (‖a‖ : ℂ)) 0 ≤ 1 := by
  rw [dist_zero_right, norm_div, Complex.norm_real, norm_norm]; exact div_self_le_one _
theorem sign_right (n : ℕ) : graph (fun z : ℂ => z / (‖z‖ : ℂ)) (n + 1) 1 := by
  show (n + 1 : ℂ) / (‖(n + 1 : ℂ)‖ : ℂ) = 1
  rw [size]; push_cast; exact div_self (Nat.cast_add_one_ne_zero n)
theorem sign_left (n : ℕ) : graph (fun z : ℂ => z / (‖z‖ : ℂ)) (-(n + 1)) (-1) := by
  show -(n + 1 : ℂ) / (‖-(n + 1 : ℂ)‖ : ℂ) = -1
  rw [norm_neg, size]; push_cast; rw [neg_div, div_self (Nat.cast_add_one_ne_zero n)]

/-! ### Roots -/

theorem croot (n : ℕ) {k : ℕ} (h : k ≠ 0) : ((n : ℂ) ^ k) ^ (1 / k : ℂ) = n := by
  have p : 0 < Real.pi / k := div_pos Real.pi_pos (by exact_mod_cast Nat.pos_of_ne_zero h)
  rw [one_div]
  haveI : NeZero k := ⟨h⟩
  exact Complex.pow_cpow_nat_inv (by rw [Complex.natCast_arg]; exact neg_neg_of_pos p) (by rw [Complex.natCast_arg]; exact p.le)
theorem croot_bounded {k : ℕ} (h : k ≠ 0) (a : ℂ) : ∃ o, ∃ C : ℝ, ∀ᶠ b in 𝓝 a, dist (b ^ (1 / k : ℂ)) o ≤ C := by
  refine ⟨0, (‖a‖ + 1) ^ (1 / k : ℝ), Filter.Eventually.mono (p := (· ∈ Metric.ball a 1)) (Metric.ball_mem_nhds a one_pos) fun b l => ?_⟩
  have l : ‖b‖ ≤ ‖a‖ + 1 := by
    have := norm_le_norm_add_norm_sub' b a; rw [← dist_eq_norm] at this; have := Metric.mem_ball.mp l; linarith
  have e : ‖b ^ (1 / k : ℂ)‖ = ‖b‖ ^ (1 / k : ℝ) := by
    have := Complex.norm_cpow_real b (1 / k : ℝ); push_cast at this; exact this
  rw [dist_zero_right, e]; exact Real.rpow_le_rpow (norm_nonneg _) l (by positivity)

/-! ### Functions that repeat themselves -/

theorem one_pi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
theorem two_pi : 2 * (Real.pi : ℂ) ≠ 0 := mul_ne_zero two_ne_zero one_pi
theorem exp_turn (a : ℂ) : Complex.exp (a + 2 * Real.pi * Complex.I) = Complex.exp a := Complex.exp_periodic a
theorem exp_back (a : ℂ) : Complex.exp (a - 2 * Real.pi * Complex.I) = Complex.exp a := Complex.exp_periodic.sub_eq a
theorem sinh_turn (a : ℂ) : Complex.sinh (a + 2 * Real.pi * Complex.I) = Complex.sinh a := by
  rw [Complex.sinh, Complex.sinh, neg_add, exp_turn, ← sub_eq_add_neg, exp_back]
theorem cosh_turn (a : ℂ) : Complex.cosh (a + 2 * Real.pi * Complex.I) = Complex.cosh a := by
  rw [Complex.cosh, Complex.cosh, neg_add, exp_turn, ← sub_eq_add_neg, exp_back]
theorem sinh_one : Complex.sinh (Real.pi / 2 * Complex.I) = Complex.I := by rw [Complex.sinh_mul_I, Complex.sin_pi_div_two, one_mul]
theorem cosh_one : Complex.cosh (Real.pi / 2 * Complex.I) = 0 := by rw [Complex.cosh_mul_I, Complex.cos_pi_div_two]
theorem quarter : Complex.cos (Real.pi / 4) ≠ 0 ∧ Complex.tan (Real.pi / 4) = 1 := by
  have c : Complex.cos (Real.pi / 4) = ((√2 / 2 : ℝ) : ℂ) := by rw [← Real.cos_pi_div_four]; push_cast; rfl
  have t : Complex.tan (Real.pi / 4) = ((1 : ℝ) : ℂ) := by rw [← Real.tan_pi_div_four]; push_cast; rfl
  exact ⟨by rw [c]; exact_mod_cast (by positivity : √2 / 2 ≠ 0), by rw [t, Complex.ofReal_one]⟩
theorem tanh_quarter : Complex.cosh (Real.pi / 4 * Complex.I) ≠ 0 ∧ Complex.tanh (Real.pi / 4 * Complex.I) = Complex.I := by
  rw [Complex.cosh_mul_I, Complex.tanh_mul_I, quarter.2, one_mul]; exact ⟨quarter.1, rfl⟩
theorem log_two : Complex.log 2 ≠ 0 := by
  rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, ← Complex.ofReal_log (by norm_num)]; exact_mod_cast (Real.log_pos (by norm_num)).ne'
theorem exp2_period : 2 * Real.pi * Complex.I / Complex.log 2 ≠ 0 := div_ne_zero Complex.two_pi_I_ne_zero log_two
theorem exp2_turn (a : ℂ) : (2 : ℂ) ^ (a + 2 * Real.pi * Complex.I / Complex.log 2) = 2 ^ a := by
  rw [Complex.cpow_def_of_ne_zero two_ne_zero, Complex.cpow_def_of_ne_zero two_ne_zero, mul_add, mul_div_cancel₀ _ log_two, exp_turn]
theorem exp2_one : (2 : ℂ) ^ (1 : ℂ) = 2 := Complex.cpow_one 2

/-! ### Near some number, as far as one wants from 0 -/

theorem pole {D : ℂ → Prop} {f : ℂ → ℂ} (a : ℂ) (d : ∀ᶠ b in 𝓝[≠] a, D b) (t : Tendsto f (𝓝[≠] a) (cobounded ℂ)) :
    VerticallyAsymptotic fun a b => D a ∧ f a = b := ⟨a, _, rfl, _, rfl, tends_part d t⟩
theorem not_zero : ∀ᶠ b in 𝓝[≠] (0 : ℂ), b ≠ 0 := eventually_mem_nhdsWithin
theorem leaves (a : ℂ) : ∀ᶠ b in cobounded ℂ, b ≠ a := eventually_ne_cobounded a
theorem inv_up : Tendsto (fun a : ℂ => a⁻¹) (𝓝[≠] 0) (cobounded ℂ) := tendsto_inv₀_nhdsNE_zero
theorem ln_up : Tendsto Complex.log (𝓝[≠] 0) (cobounded ℂ) := by
  rw [← tendsto_norm_atTop_iff_cobounded]
  refine tendsto_atTop_mono (fun a => (neg_le_abs _).trans (Complex.abs_re_le_norm _)) ?_
  simp only [Complex.log_re]
  exact tendsto_neg_atBot_atTop.comp (Real.tendsto_log_nhdsGT_zero.comp (tendsto_norm_nhdsNE_zero))
theorem derivative_near {f : ℂ → ℂ} {a d : ℂ} (h : HasDerivAt f d a) (n : d ≠ 0) (z : f a = 0) : ∀ᶠ b in 𝓝[≠] a, f b ≠ 0 :=
  (h.eventually_ne n (c := 0)).mono fun _ k => k
theorem quotient_up {f g : ℂ → ℂ} {a : ℂ} (hf : ContinuousAt f a) (f0 : f a ≠ 0) (hg : ContinuousAt g a) (g0 : g a = 0) (n : ∀ᶠ b in 𝓝[≠] a, g b ≠ 0) :
    Tendsto (fun b => f b / g b) (𝓝[≠] a) (cobounded ℂ) := by
  rw [← tendsto_norm_atTop_iff_cobounded]
  simp only [norm_div, div_eq_mul_inv (‖f _‖)]
  refine (hf.norm.tendsto.mono_left nhdsWithin_le_nhds).pos_mul_atTop (norm_pos_iff.mpr f0) (tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.mpr ⟨?_, n.mono fun _ k => norm_pos_iff.mpr k⟩))
  have := hg.norm.tendsto.mono_left (nhdsWithin_le_nhds (s := {a}ᶜ))
  rwa [g0, norm_zero] at this
theorem tan_near : ∀ᶠ b in 𝓝[≠] (Real.pi / 2 : ℂ), Complex.cos b ≠ 0 :=
  derivative_near (Complex.hasDerivAt_cos _) (by rw [Complex.sin_pi_div_two]; norm_num) Complex.cos_pi_div_two
theorem tan_up : Tendsto Complex.tan (𝓝[≠] (Real.pi / 2 : ℂ)) (cobounded ℂ) :=
  quotient_up Complex.continuous_sin.continuousAt (by rw [Complex.sin_pi_div_two]; exact one_ne_zero) Complex.continuous_cos.continuousAt Complex.cos_pi_div_two tan_near
theorem tanh_near : ∀ᶠ b in 𝓝[≠] (Real.pi / 2 * Complex.I), Complex.cosh b ≠ 0 :=
  derivative_near (Complex.hasDerivAt_cosh _) (by rw [sinh_one]; exact Complex.I_ne_zero) cosh_one
theorem tanh_up : Tendsto Complex.tanh (𝓝[≠] (Real.pi / 2 * Complex.I)) (cobounded ℂ) :=
  quotient_up Complex.continuous_sinh.continuousAt (by rw [sinh_one]; exact Complex.I_ne_zero) Complex.continuous_cosh.continuousAt cosh_one tanh_near
theorem cgamma_up : Tendsto Complex.Gamma (𝓝[≠] 0) (cobounded ℂ) := by
  have t := Complex.tendsto_self_mul_Gamma_nhds_zero
  rw [← tendsto_norm_atTop_iff_cobounded]
  have := (t.norm).pos_mul_atTop (by rw [norm_one]; exact one_pos) (tendsto_inv_nhdsGT_zero.comp tendsto_norm_nhdsNE_zero)
  refine this.congr' (not_zero.mono fun b h => ?_)
  have := norm_pos_iff.mpr h
  simp only [Function.comp, norm_mul]; field_simp
theorem cgamma_near : ∀ᶠ b in 𝓝[≠] (0 : ℂ), Complex.Gamma b ≠ 0 :=
  (cgamma_up.eventually (eventually_ne_cobounded 0)).mono fun _ k => k

/-! ### Logarithms -/

section
variable {b : ℂ} {q : ℕ} (e : (q : ℂ) = b) (h : 2 ≤ q)
include e h
theorem log_base : Complex.log b = (Real.log q : ℂ) ∧ Real.log q ≠ 0 := by
  subst e
  exact ⟨by rw [show (q : ℂ) = ((q : ℝ) : ℂ) by push_cast; rfl, ← Complex.ofReal_log q.cast_nonneg], (Real.log_pos (by exact_mod_cast h)).ne'⟩
theorem log_up : Tendsto (fun a => Complex.log a / Complex.log b) (𝓝[≠] 0) (cobounded ℂ) := by
  have n := (log_base e h).2
  rw [(log_base e h).1, ← tendsto_norm_atTop_iff_cobounded]
  simp only [norm_div]
  exact (tendsto_norm_atTop_iff_cobounded.mpr ln_up).atTop_div_const (norm_pos_iff.mpr (by exact_mod_cast n))
theorem log_power (n : ℕ) : (fun a x => a ≠ 0 ∧ Complex.log a / Complex.log b = x : ℂ → ℂ → Prop) ((q : ℂ) ^ (2 * n)) (2 * n : ℕ) := by
  have q0 : (q : ℂ) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
  refine ⟨pow_ne_zero _ q0, ?_⟩
  rw [(log_base e h).1, show ((q : ℂ) ^ (2 * n)) = (((q : ℝ) ^ (2 * n) : ℝ) : ℂ) by push_cast; rfl, ← Complex.ofReal_log (by positivity), Real.log_pow,
    Complex.ofReal_mul, mul_div_cancel_right₀ _ (by exact_mod_cast (log_base e h).2)]; push_cast; rfl
omit e in
theorem power_size (n : ℕ) : (n : ℝ) ≤ ‖(q : ℂ) ^ (2 * n)‖ := by
  rw [norm_pow, Complex.norm_natCast]; exact_mod_cast (Nat.le_mul_of_pos_left n two_pos).trans (Nat.lt_pow_self h).le
omit e in
theorem power_far (n : ℕ) : n * ‖((2 * n : ℕ) : ℂ)‖ ≤ ‖(q : ℂ) ^ (2 * n)‖ := by
  rw [norm_pow, Complex.norm_natCast, Complex.norm_natCast]; exact_mod_cast (exp2_big n).trans (Nat.pow_le_pow_left h _)
end

end Odbas.FarAway
