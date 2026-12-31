import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.LinearCombination
import Odbas.Domains

/-! √, ³√ and ln on ℂ. Each number has several square roots: these functions choose the one that is
nearest to the positive numbers, and so they jump when one goes all around 0. -/

namespace Odbas.ComplexRoots
open Complex

/-- The point of the unit circle with the angle t. -/
noncomputable def turn (t : ℝ) : ℂ := exp (t * I)
theorem turn_continuous : Continuous turn := by unfold turn; fun_prop
theorem turn_ne (t : ℝ) : turn t ≠ 0 := exp_ne_zero _
theorem turn_zero : turn 0 = 1 := by simp [turn]
theorem turn_two_pi : turn (2 * Real.pi) = 1 := by
  rw [turn]; push_cast; exact exp_two_pi_mul_I

/-- Go around 0. If ln were continuous, its imaginary part would grow by 2π, and yet come back. -/
theorem log_jumps : ¬ ContinuousOn log {a | a ≠ 0} := fun c => by
  have c : Continuous fun t : ℝ => (log (turn t)).im - t :=
    (continuous_im.comp (c.comp_continuous turn_continuous turn_ne)).sub continuous_id
  obtain ⟨t, _, h⟩ := intermediate_value_Icc' (by positivity : 0 ≤ 2 * Real.pi) c.continuousOn
    (show -Real.pi ∈ Set.Icc _ _ by
      simp only [turn_two_pi, turn_zero, log_one, zero_im]
      constructor <;> linarith [Real.pi_pos])
  have h : (log (turn t)).im - t = -Real.pi := h
  -- half a turn away from t, one gets −turn t
  have e : exp (log (turn t)) = turn t := exp_log (turn_ne t)
  have r : (log (turn t)).re = 0 := by
    rw [log_re, turn, norm_exp_ofReal_mul_I, Real.log_one]
  have l : log (turn t) = t * I - Real.pi * I := by
    apply Complex.ext
    · simp [r]
    · simp; linarith
  rw [l, exp_sub, exp_pi_mul_I, ← turn] at e
  have := turn_ne t
  exact this (by linear_combination (-1 / 2 : ℂ) * e)

/-- The same for the roots: f(turn t) / turn(t/n) is a root of 1, and it goes from 1 to another one. -/
theorem root_jumps {n : ℕ} (hn : n = 2 ∨ n = 3) {f : ℂ → ℂ} (root : ∀ a, f a ^ n = a) (one : f 1 = 1) :
    ¬ Continuous f := fun c => by
  have n0 : (n : ℝ) ≠ 0 := by rcases hn with rfl | rfl <;> norm_num
  have c : Continuous fun t : ℝ => (f (turn t) * turn (-(t / n))).re := by
    have := turn_continuous; fun_prop
  have last : (turn (-(2 * Real.pi / n))).re < 0 := by
    rw [turn, exp_ofReal_mul_I_re, Real.cos_neg]
    rcases hn with rfl | rfl
    · rw [show 2 * Real.pi / (2 : ℕ) = Real.pi by push_cast; ring, Real.cos_pi]; norm_num
    · rw [show 2 * Real.pi / (3 : ℕ) = Real.pi - Real.pi / 3 by push_cast; ring, Real.cos_pi_sub,
        Real.cos_pi_div_three]; norm_num
  obtain ⟨t, _, h⟩ := intermediate_value_Icc' (by positivity : 0 ≤ 2 * Real.pi) c.continuousOn
    (show (0 : ℝ) ∈ Set.Icc _ _ by
      simp only [turn_two_pi, turn_zero, one, one_mul, zero_div, neg_zero, one_re]
      exact ⟨last.le, zero_le_one⟩)
  have h : (f (turn t) * turn (-(t / n))).re = 0 := h
  -- no root of 1 for the degrees 2 and 3 has a real part equal to 0
  have p : (f (turn t) * turn (-(t / n))) ^ n = 1 := by
    rw [mul_pow, root, turn, turn, ← exp_nat_mul, ← exp_add]
    have : (n : ℂ) ≠ 0 := by exact_mod_cast n0
    rw [show (t * I + n * ((-(t / n) : ℝ) * I) : ℂ) = 0 by push_cast; field_simp; ring, exp_zero]
  generalize f (turn t) * turn (-(t / n)) = z at h p
  have z' : z = z.im * I := by apply Complex.ext <;> simp [h]
  rw [z'] at p
  rcases hn with rfl | rfl
  · have := congrArg re p
    rw [mul_pow, I_sq] at this; norm_cast at this
    simp at this; nlinarith [sq_nonneg z.im]
  · have := congrArg re p
    rw [mul_pow, I_pow_three, ← ofReal_pow, re_ofReal_mul] at this
    simp at this

/-- For fourth roots, i and −i are roots of 1 too, whose real part is 0. But that of none is 1/2. -/
theorem fourth_root_jumps {f : ℂ → ℂ} (root : ∀ a, f a ^ 4 = a) (one : f 1 = 1) : ¬ Continuous f := fun c => by
  have c : Continuous fun t : ℝ => (f (turn t) * turn (-(t / 4))).re := by
    have := turn_continuous; fun_prop
  have last : (turn (-(2 * Real.pi / 4))).re = 0 := by
    rw [turn, exp_ofReal_mul_I_re, Real.cos_neg, show 2 * Real.pi / 4 = Real.pi / 2 by ring, Real.cos_pi_div_two]
  obtain ⟨t, _, h⟩ := intermediate_value_Icc' (by positivity : 0 ≤ 2 * Real.pi) c.continuousOn
    (show (1 / 2 : ℝ) ∈ Set.Icc _ _ by
      simp only [turn_two_pi, turn_zero, one, one_mul, zero_div, neg_zero, one_re, last]
      constructor <;> norm_num)
  have h : (f (turn t) * turn (-(t / 4))).re = 1 / 2 := h
  have p : (f (turn t) * turn (-(t / 4))) ^ 4 = 1 := by
    rw [mul_pow, root, turn, turn, ← exp_nat_mul, ← exp_add,
      show (t * I + (4 : ℕ) * ((-(t / 4) : ℝ) * I) : ℂ) = 0 by push_cast; ring, exp_zero]
  generalize f (turn t) * turn (-(t / 4)) = z at h p
  have p : (z ^ 2 - 1) * (z ^ 2 + 1) = 0 := by linear_combination p
  -- z² is 1 or −1, so that x y = 0 and x² − y² = ±1, for z = x + i y
  have im : z.re * z.im = 0 := by
    rcases mul_eq_zero.mp p with p | p <;>
      · have := congrArg im p; simp [pow_two] at this; linarith
  have y : z.im = 0 := by rw [h] at im; linarith
  rcases mul_eq_zero.mp p with p | p <;>
    · have := congrArg re p; simp [pow_two, h, y] at this; norm_num at this

/-! ### The roots that Mathlib chooses -/

variable {n : ℕ}
theorem root_pow (n0 : n ≠ 0) (a : ℂ) : (a ^ (1 / n : ℂ)) ^ n = a := by
  rw [one_div]; exact cpow_nat_inv_pow a n0
theorem root_real {n : ℕ} (n0 : n ≠ 0) {r : ℝ} (h : 0 ≤ r) : ((r ^ n : ℝ) : ℂ) ^ (1 / n : ℂ) = r := by
  have : ((1 / n : ℝ) : ℂ) = (1 / n : ℂ) := by push_cast; rfl
  rw [← this, ← ofReal_cpow (by positivity), one_div, Real.pow_rpow_inv_natCast h n0]

/-- The real part of a root is not negative, from the square roots on. -/
theorem root_re {n : ℕ} (n2 : 2 ≤ n) (z : ℂ) : 0 ≤ (z ^ (1 / n : ℂ)).re := by
  have n0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have two : (2 : ℝ) ≤ n := by exact_mod_cast n2
  rcases eq_or_ne z 0 with rfl | z0
  · rw [zero_cpow (by simp; omega)]; simp
  · rw [cpow_def_of_ne_zero z0, exp_re]
    have : (log z * (1 / n : ℂ)).im = z.arg / n := by
      rw [show (1 / n : ℂ) = ((1 / n : ℝ) : ℂ) by push_cast; rfl, im_mul_ofReal, log_im]; ring
    rw [this]
    refine mul_nonneg (Real.exp_pos _).le (Real.cos_nonneg_of_mem_Icc ⟨?_, ?_⟩)
    · rw [le_div_iff₀ n0]; nlinarith [neg_pi_lt_arg z, Real.pi_pos]
    · rw [div_le_iff₀ n0]; nlinarith [arg_le_pi z, Real.pi_pos]

end Odbas.ComplexRoots
