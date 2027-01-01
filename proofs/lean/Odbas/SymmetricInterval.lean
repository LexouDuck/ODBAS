import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Nat.Prime.Int
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Odbas.Averages
import Odbas.Unary

/-! The interval [−1;1]: speeds when 1 is that of light, correlations, and the values of sine and cosine.
The addition of speeds is in `Odbas/Speeds.lean`. -/

namespace Odbas.SymmetricInterval
open Unary

/-- The numbers from −1 to 1. -/
abbrev I := {x : ℝ // -1 ≤ x ∧ x ≤ 1}

/-- (a + b) / 2 -/
noncomputable def mean (a b : I) : I :=
  ⟨(a.1 + b.1) / 2, by linarith [a.2.1, b.2.1], by linarith [a.2.2, b.2.2]⟩
/-- −a -/
def neg (a : I) : I := ⟨-a.1, by linarith [a.2.2], by linarith [a.2.1]⟩
/-- |a| -/
def abs (a : I) : I := ⟨|a.1|, by linarith [abs_nonneg a.1], abs_le.mpr a.2⟩
/-- √(1 − a²): from the sine of an angle to its cosine, but for the sign. -/
noncomputable def complement (a : I) : I := ⟨√(1 - a.1 ^ 2), by linarith [Real.sqrt_nonneg (1 - a.1 ^ 2)],
  Real.sqrt_le_one.mpr (by linarith [sq_nonneg a.1])⟩
/-- 2a² − 1: from the cosine of an angle to that of its double. -/
def double (a : I) : I := ⟨2 * a.1 ^ 2 - 1, by linarith [sq_nonneg a.1], by nlinarith [a.2.1, a.2.2]⟩

def zero : I := ⟨0, by norm_num⟩
def one : I := ⟨1, by norm_num⟩
def minus : I := ⟨-1, by norm_num⟩
theorem value {a b : I} (h : a = b) : a.1 = b.1 := congrArg Subtype.val h
theorem mean_mean : Averages.Mean mean Subtype.val zero one :=
  ⟨Subtype.ext, fun _ _ => rfl, fun h => zero_ne_one (value h)⟩

/-! ### √(1 − a²) -/

theorem at_zero : complement zero = one := Subtype.ext (by simp [complement, zero, one])
theorem at_one : complement one = zero := Subtype.ext (by simp [complement, zero, one])
theorem at_minus : complement minus = zero := Subtype.ext (by simp [complement, zero, minus])
theorem square_inside (a : I) : 0 ≤ 1 - a.1 ^ 2 := by nlinarith [a.2.1, a.2.2]
theorem complement_twice (a : I) : complement (complement a) = abs a := Subtype.ext <| by
  simp only [complement, abs]
  rw [Real.sq_sqrt (square_inside a), sub_sub_cancel, Real.sqrt_sq_eq_abs]
theorem complement_abs (a : I) : complement (abs a) = complement a := Subtype.ext <| by
  simp only [complement, abs, sq_abs]
theorem complement_potent : Potent complement := fun a =>
  ⟨1, (congrArg complement (complement_twice a)).trans (complement_abs a)⟩
/-- The cosine and the sine of 45°. -/
noncomputable def diagonal : I := ⟨√(1 / 2), by linarith [Real.sqrt_nonneg (1 / 2 : ℝ)],
  Real.sqrt_le_one.mpr (by norm_num)⟩
theorem complement_diagonal : complement diagonal = diagonal := Subtype.ext <| by
  simp only [complement, diagonal]; rw [Real.sq_sqrt (by norm_num)]; norm_num
theorem only_diagonal {a : I} (h : complement a = a) : a = diagonal := Subtype.ext <| by
  have h : √(1 - a.1 ^ 2) = a.1 := value h
  have p : 0 ≤ a.1 := h ▸ Real.sqrt_nonneg _
  have := Real.sq_sqrt (square_inside a)
  rw [h] at this
  exact (Real.sqrt_eq_iff_mul_self_eq (by norm_num) p).mpr (by linarith) |>.symm

/-! ### 2a² − 1 -/

theorem double_surjective : Surjective double := fun a =>
  ⟨⟨√((1 + a.1) / 2), by linarith [Real.sqrt_nonneg ((1 + a.1) / 2)],
    Real.sqrt_le_one.mpr (by linarith [a.2.2])⟩, Subtype.ext <| by
    simp only [double]; rw [Real.sq_sqrt (by linarith [a.2.1])]; ring⟩
noncomputable def third : I := ⟨1 / 3, by norm_num⟩
/-- From 1/3, the results are fractions whose denominator is 3, 3², 3⁴, 3⁸… when simplified, so that none
comes back. -/
theorem double_third (n : ℕ) : ∃ p : ℤ, ¬ 3 ∣ p ∧ (power double third n).1 * 3 ^ 2 ^ n = p := by
  induction n with
  | zero => exact ⟨1, by decide, by norm_num [third]⟩
  | succ n ih =>
    obtain ⟨p, h, k⟩ := ih
    refine ⟨2 * p ^ 2 - (3 ^ 2 ^ n) ^ 2, fun d => h ?_, ?_⟩
    · have : (3 : ℤ) ∣ (3 ^ 2 ^ n) ^ 2 := dvd_pow (dvd_pow_self 3 (by positivity)) two_ne_zero
      have := (Int.dvd_add_right this).mpr d
      rw [add_sub_cancel] at this
      exact Int.prime_three.dvd_of_dvd_pow ((Int.prime_three.dvd_mul.mp this).resolve_left (by decide))
    · show (2 * (power double third n).1 ^ 2 - 1) * 3 ^ 2 ^ (n + 1) = _
      push_cast; rw [← k, pow_succ 2 n, pow_mul]; ring
theorem double_not_potent : ¬ Potent double := fun h => by
  obtain ⟨n, h⟩ := h third
  have h : power double third (n + 2) = power double third 1 := h
  obtain ⟨p, hp, k⟩ := double_third (n + 2)
  obtain ⟨q, _, l⟩ := double_third 1
  rw [h] at k
  refine hp ⟨q * 3 ^ (2 ^ (n + 2) - 3), ?_⟩
  have e : 2 ^ (n + 2) = 2 + 1 + (2 ^ (n + 2) - 3) := by
    have : 1 ≤ 2 ^ n := Nat.one_le_two_pow
    have : 2 ^ (n + 2) = 4 * 2 ^ n := by rw [pow_add]; ring
    omega
  have : (p : ℝ) = 3 * (q * 3 ^ (2 ^ (n + 2) - 3)) := by
    rw [← k, ← l]; conv_lhs => rw [e]
    rw [pow_add, pow_add]; ring
  exact_mod_cast this

end Odbas.SymmetricInterval
