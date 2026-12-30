import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.NormNum
import Odbas.ComplexRoots
import Odbas.Domains
import Odbas.NearMisses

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
/-- x + i y is a fixed point when x = y cos(y) / sin(y) and eˣ = y / sin(y): there is such a y between
π/4 and π/2. -/
private theorem fixed : ∃ z, (fun a b => a ≠ 0 ∧ Complex.log a = b : ℂ → ℂ → Prop) z z := by
  let g (y : ℝ) : ℝ := Real.log (y / Real.sin y) - y * Real.cos y / Real.sin y
  have p := Real.pi_gt_three
  have sin_pos {y : ℝ} (h : y ∈ Set.Icc (Real.pi / 4) (Real.pi / 2)) : 0 < Real.sin y :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith [h.1]) (by linarith [h.2])
  have c : ContinuousOn g (Set.Icc (Real.pi / 4) (Real.pi / 2)) := by
    refine ContinuousOn.sub (ContinuousOn.log ?_ fun y h => ?_) ?_
    · exact continuousOn_id.div Real.continuous_sin.continuousOn fun y h => (sin_pos h).ne'
    · exact (div_pos (by linarith [h.1]) (sin_pos h)).ne'
    · exact (by fun_prop : Continuous fun y => y * Real.cos y).continuousOn.div Real.continuous_sin.continuousOn
        fun y h => (sin_pos h).ne'
  have low : g (Real.pi / 4) ≤ 0 := by
    have s : (0 : ℝ) < √2 / 2 := by positivity
    have q : 1.4 < √2 := by rw [Real.lt_sqrt] <;> norm_num
    have l := Real.log_le_sub_one_of_pos (show 0 < Real.pi / 4 / (√2 / 2) by positivity)
    have u : Real.pi / 4 / (√2 / 2) ≤ 1.2 := by rw [div_le_iff₀ s]; linarith [Real.pi_lt_d2]
    show Real.log _ - _ ≤ 0
    rw [Real.sin_pi_div_four, Real.cos_pi_div_four, mul_div_cancel_right₀ _ s.ne']; linarith
  have high : 0 ≤ g (Real.pi / 2) := by
    show 0 ≤ Real.log _ - _
    rw [Real.sin_pi_div_two, Real.cos_pi_div_two, mul_zero, zero_div, sub_zero, div_one]
    exact Real.log_nonneg (by linarith)
  obtain ⟨y, h, k⟩ := intermediate_value_Icc (by linarith) c ⟨low, high⟩
  have s := sin_pos h
  have y0 : 0 < y := by linarith [h.1]
  have k : Real.log (y / Real.sin y) = y * Real.cos y / Real.sin y := sub_eq_zero.mp k
  have e : Real.exp (y * Real.cos y / Real.sin y) = y / Real.sin y := by
    rw [← k, Real.exp_log (div_pos y0 s)]
  have c1 : y / Real.sin y * Real.cos y = y * Real.cos y / Real.sin y := by ring
  have s1 : y / Real.sin y * Real.sin y = y := div_mul_cancel₀ _ s.ne'
  rw [← c1] at e
  generalize y / Real.sin y = r at *
  have e : exp ((r * Real.cos y : ℝ) + y * I) = (r * Real.cos y : ℝ) + y * I := by
    rw [exp_add, ← ofReal_exp, e, exp_mul_I, ← ofReal_cos, ← ofReal_sin, mul_add, ← mul_assoc, ← ofReal_mul,
      ← ofReal_mul, s1]
  refine ⟨_, e ▸ exp_ne_zero _, ?_⟩
  have i : ((r * Real.cos y : ℝ) + y * I : ℂ).im = y := by simp only [add_im, ofReal_im, mul_im, I_im, I_re, ofReal_re]; ring
  have := log_exp (x := (r * Real.cos y : ℝ) + y * I) (by rw [i]; linarith) (by rw [i]; linarith [h.2])
  rwa [e] at this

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

end unary.complex.ln
