import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring

def sqrt_mul (a b : ℝ) : ℝ := Real.sqrt (a * b)

def IsRational (x : ℝ) : Prop := ∃ (p q : ℤ), q ≠ 0 ∧ x = (p : ℝ) / (q : ℝ)

example : ¬ ((∀ (a b : ℝ), IsRational a → IsRational b → IsRational (sqrt_mul a b))) := by
  push_neg
  use 1, 2
  constructor
  · use 1, 1; constructor; norm_num; rfl
  · use 2, 1; constructor; norm_num; rfl
  intro h
  -- Assume sqrt(2) is rational.
  have sqrt_2_is_rational : IsRational (Real.sqrt 2) := h
  unfold IsRational at sqrt_2_is_rational
  rcases sqrt_2_is_rational with ⟨p, q, hq⟩
  rcases hq with ⟨hq_ne_zero, hq_eq⟩

  -- sqrt(2) = p/q implies 2 = (p/q)^2.
  have h_sq : 2 = (p : ℝ) * p / ((q : ℝ) * q) := by
    rw [hq_eq, Real.sq_sqrt (by norm_num), div_mul_div]
    field_simp
    ring

  -- 2 * q^2 = p^2
  have h_int : 2 * (q * q) = p * p := by
    have h_mult_q_sq : 2 * ((q : ℝ) * (q : ℝ)) = (p : ℝ) * (p : ℝ) := by
      rw [h_sq]
      ring
    norm_cast at h_mult_q_sq
    exact h_mult_q_sq

  -- p^2 is even, so p is even.
  have p_even : Even p := even_of_even_sq (Exists.intro (q * q) h_int)
  rcases p_even with ⟨k, hk⟩

  -- 2 * q^2 = (2k)^2 = 4k^2.
  have h_q : q * q = 2 * (k * k) := by
    rw [hk] at h_int
    ring at h_int
    have : (2 : ℤ) ≠ 0 := by norm_num
    linarith

  -- q^2 is even, so q is even.
  have q_even : Even q := even_of_even_sq (Exists.intro (k * k) h_q)

  -- p and q are both even, contradicting hq_ne_zero.
  rcases q_even with ⟨l, hl⟩

  have q_ne_zero : (q:ℝ) ≠ 0 := by
    norm_cast
    exact hq_ne_zero

  have contra : (2 * l:ℝ) = 0 := by
    rw[hl]
    norm_cast
    norm_num

  exact False.elim (q_ne_zero contra)
