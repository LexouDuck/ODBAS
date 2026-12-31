import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Odbas.ComplexRoots
import Odbas.Domains

/-! ln(z) / c, for a positive number c: with c = ln(2), it is the logarithm in base 2. -/

namespace Odbas.ComplexLogarithms
open Domains PartialUnary

/-- x + i y is a fixed point when, with t = c y, x = y cos(t) / sin(t) and e^(c x) = y / sin(t): there is
such a t between π/4 and 2π/3. -/
theorem fixed {c : ℝ} (c1 : 0.69 < c) (c2 : c < 2.32) : ∃ z : ℂ, z ≠ 0 ∧ Complex.log z / c = z := by
  let g (t : ℝ) : ℝ := Real.log (t / c / Real.sin t) - t * Real.cos t / Real.sin t
  have p := Real.pi_gt_d2
  have q := Real.pi_lt_d2
  have c0 : 0 < c := by linarith
  have sin_pos {t : ℝ} (h : t ∈ Set.Icc (Real.pi / 4) (Real.pi - Real.pi / 3)) : 0 < Real.sin t :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith [h.1]) (by linarith [h.2])
  have cont : ContinuousOn g (Set.Icc (Real.pi / 4) (Real.pi - Real.pi / 3)) := by
    refine ContinuousOn.sub (ContinuousOn.log ?_ fun t h => ?_) ?_
    · exact (continuousOn_id.div_const c).div Real.continuous_sin.continuousOn fun t h => (sin_pos h).ne'
    · exact (div_pos (div_pos (by linarith [h.1]) c0) (sin_pos h)).ne'
    · exact (by fun_prop : _root_.Continuous fun t => t * Real.cos t).continuousOn.div
        Real.continuous_sin.continuousOn fun t h => (sin_pos h).ne'
  have low : g (Real.pi / 4) ≤ 0 := by
    have s : (0 : ℝ) < √2 / 2 := by positivity
    have r : 1.41 < √2 := by rw [Real.lt_sqrt] <;> norm_num
    -- ln(x) = ln(2 × x / 2) ≤ ln(2) + x / 2 − 1
    have pos : 0 < Real.pi / 4 / c / (√2 / 2) := by positivity
    have l := Real.log_le_sub_one_of_pos (half_pos pos)
    rw [Real.log_div pos.ne' two_ne_zero] at l
    have l2 := Real.log_two_lt_d9
    have u : Real.pi / 4 / c / (√2 / 2) ≤ 1.63 := by
      rw [div_le_iff₀ s, div_le_iff₀ c0]; nlinarith
    show Real.log _ - _ ≤ 0
    rw [Real.sin_pi_div_four, Real.cos_pi_div_four, mul_div_cancel_right₀ _ s.ne']; linarith
  have high : 0 ≤ g (Real.pi - Real.pi / 3) := by
    have s : (0 : ℝ) < √3 / 2 := by positivity
    have r : √3 < 1.7321 := by rw [Real.sqrt_lt'] <;> norm_num
    show 0 ≤ Real.log _ - _
    rw [Real.sin_pi_sub, Real.cos_pi_sub, Real.sin_pi_div_three, Real.cos_pi_div_three]
    refine sub_nonneg.mpr (le_trans ?_ (Real.log_nonneg ?_))
    · exact div_nonpos_of_nonpos_of_nonneg (by nlinarith) s.le
    · rw [le_div_iff₀ s, le_div_iff₀ c0]; nlinarith
  obtain ⟨t, h, k⟩ := intermediate_value_Icc (by linarith) cont ⟨low, high⟩
  have s := sin_pos h
  have t0 : 0 < t := by linarith [h.1]
  have k : Real.log (t / c / Real.sin t) = t * Real.cos t / Real.sin t := sub_eq_zero.mp k
  have e : Real.exp (t * Real.cos t / Real.sin t) = t / c / Real.sin t := by
    rw [← k, Real.exp_log (div_pos (div_pos t0 c0) s)]
  have c0' : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr c0.ne'
  have s1 : t / c / Real.sin t * Real.sin t = t / c := div_mul_cancel₀ _ s.ne'
  have s2 : t * Real.cos t / Real.sin t = c * (t / c / Real.sin t * Real.cos t) := by field_simp
  rw [s2] at e
  generalize t / c / Real.sin t = r at *
  have e : Complex.exp ((c * (r * Real.cos t) : ℝ) + t * Complex.I) = (r * Real.cos t : ℝ) + (t / c : ℝ) * Complex.I := by
    rw [Complex.exp_add, ← Complex.ofReal_exp, e, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, mul_add,
      ← mul_assoc, ← Complex.ofReal_mul, ← Complex.ofReal_mul, s1]
  refine ⟨_, e ▸ Complex.exp_ne_zero _, ?_⟩
  have i : ((c * (r * Real.cos t) : ℝ) + t * Complex.I : ℂ).im = t := by simp
  have := Complex.log_exp (x := (c * (r * Real.cos t) : ℝ) + t * Complex.I) (by rw [i]; linarith)
    (by rw [i]; linarith [h.2])
  rw [e] at this
  rw [this]; push_cast; field_simp

abbrev L (k : ℂ) (a b : ℂ) : Prop := a ≠ 0 ∧ Complex.log a / k = b

/-- `k` is the logarithm of `b`. -/
structure Base (k b : ℂ) : Prop where
  real : ∃ c : ℝ, k = c ∧ 0.69 < c ∧ c < 2.32
  log : Complex.log b = k
  ne : b ≠ 0
  ne_one : b ≠ 1

variable {k b : ℂ} (r : Base k b)
include r

theorem k_ne : k ≠ 0 := by
  obtain ⟨c, rfl, h, _⟩ := r.real; exact Complex.ofReal_ne_zero.mpr (by linarith)
theorem one : L k 1 0 := ⟨one_ne_zero, by rw [Complex.log_one, zero_div]⟩
theorem base : L k b 1 := ⟨r.ne, by rw [r.log, div_self (k_ne r)]⟩
omit r in
theorem no : ¬ (0 : ℂ) ≠ 0 := not_not.mpr rfl
theorem injective : Injective (L k) := fun a c x ⟨h, e⟩ ⟨m, f⟩ => by
  rw [← Complex.exp_log h, ← Complex.exp_log m, ← div_mul_cancel₀ (Complex.log a) (k_ne r), e, ← f,
    div_mul_cancel₀ _ (k_ne r)]
theorem hasFixedPoint : HasFixedPoint (L k) := by
  obtain ⟨c, rfl, h, l⟩ := r.real; exact fixed h l
theorem not_antiIdentity : ¬ AntiIdentity (L k) := (hasFixedPoint r).elim fun x h k => k x h
theorem not_constant : ¬ Constant (L k) := Domains.not_constant (one r) (b := 0) fun h => no h.1
theorem not_idempotent : ¬ Idempotent (L k) := Domains.not_idempotent (one r) fun h => no h.1
theorem not_unipotent : ¬ Unipotent (L k) := Domains.not_unipotent (base r) (one r) no
theorem not_potent : ¬ Potent (L k) := Domains.not_potent (one r) no
theorem not_periodic : ¬ Periodic (L k) := Domains.not_periodic (injective r) (one r)
/-- The logarithm of −1 has the imaginary part π. -/
theorem minus {x : ℂ} (h : L k (-1) x) : x ≠ 0 := fun e => by
  have := injective r _ _ _ (e ▸ h) (one r); norm_num at this
theorem not_even : ¬ PartialUnary.Even (L k) := Domains.not_even (one r) fun h => minus r h rfl
theorem not_odd : ¬ PartialUnary.Odd (L k) := Domains.not_odd (one r) fun h => minus r h neg_zero
theorem not_additive : ¬ Additive (L k) := Domains.not_additive (one r) (one r) fun h => by
  rw [add_zero] at h
  have := injective r _ _ _ h (one r); norm_num at this
theorem not_multiplicative : ¬ Multiplicative (L k) := Domains.not_multiplicative (one r) (base r) fun h => by
  rw [one_mul, zero_mul] at h; exact r.ne_one (injective r _ _ _ h (one r))
/-- A number with the logarithm 2πi would be 1, that has the logarithm 0. -/
theorem not_surjective : ¬ Surjective (L k) := fun h => by
  obtain ⟨x, h, e⟩ := h (2 * Real.pi * Complex.I / k)
  have l : Complex.log x = 2 * Real.pi * Complex.I := (div_left_inj' (k_ne r)).mp e
  have x1 : x = 1 := by rw [← Complex.exp_log h, l, Complex.exp_two_pi_mul_I]
  rw [x1, Complex.log_one] at l; exact Complex.two_pi_I_ne_zero l.symm
theorem not_continuous : ¬ PartialUnary.Continuous (L k) := fun ⟨g, e, c⟩ => ComplexRoots.log_jumps <| by
  have : domain (L k) = {a | a ≠ 0} := domain_eq
  rw [this] at c
  exact (c.mul_const k).congr fun a h => by
    show _ = g a * k; rw [e a _ ⟨h, rfl⟩, div_mul_cancel₀ _ (k_ne r)]
theorem not_differentiable : ¬ PartialUnary.Differentiable (L k) := fun ⟨g, e, c⟩ =>
  not_continuous r ⟨g, e, c.continuousOn⟩
theorem not_continuouslyDifferentiable : ¬ PartialUnary.ContinuouslyDifferentiable (L k) :=
  fun ⟨g, e, c⟩ => not_continuous r ⟨g, e, c.continuousOn⟩
theorem not_smooth : ¬ PartialUnary.Smooth (L k) := fun ⟨g, e, c⟩ => not_continuous r ⟨g, e, c.continuousOn⟩
theorem not_analytic : ¬ PartialUnary.Analytic (L k) := fun ⟨g, e, c⟩ => not_continuous r ⟨g, e, c.continuousOn⟩

omit r in
theorem two : Base (Complex.log 2) 2 where
  real := ⟨Real.log 2, by rw [Complex.ofReal_log zero_le_two, Complex.ofReal_ofNat], by linarith [Real.log_two_gt_d9],
    by linarith [Real.log_two_lt_d9]⟩
  log := rfl
  ne := two_ne_zero
  ne_one := by norm_num
omit r in
theorem ten : Base (Complex.log 10) 10 where
  real := by
    refine ⟨Real.log 10, by rw [Complex.ofReal_log (by norm_num), Complex.ofReal_ofNat], ?_, ?_⟩
    · linarith [Real.log_two_gt_d9, Real.log_lt_log two_pos (show (2 : ℝ) < 10 by norm_num)]
    · -- 10³ < 2¹⁰
      have := Real.log_lt_log (by norm_num) (show (10 : ℝ) ^ 3 < 2 ^ 10 by norm_num)
      rw [Real.log_pow, Real.log_pow] at this; push_cast at this
      linarith [Real.log_two_lt_d9]
  log := rfl
  ne := by norm_num
  ne_one := by norm_num

end Odbas.ComplexLogarithms
