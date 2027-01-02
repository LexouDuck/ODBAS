import Odbas.RealExponentials
import Odbas.Slopes

/-! How steep the usual functions on ℚ are. -/

namespace Odbas.RationalSlopes
open Steepness

theorem cast (a b : ℚ) : dist (a : ℝ) (b : ℝ) = dist a b := (Rat.dist_eq a b).symm
/-- What is uniformly continuous on ℝ is so on ℚ too. -/
theorem from_real {g : ℚ → ℚ → Prop} {r : ℝ → ℝ → Prop} (h : ∀ a x : ℚ, g a x → r a x) (u : PartialUnary.UniformlyContinuous r) :
    PartialUnary.UniformlyContinuous g := by
  obtain ⟨f, i, u⟩ := u
  refine uniform_of fun ε e => ?_
  obtain ⟨δ, d, l⟩ := Metric.uniformContinuousOn_iff.mp u ε e
  refine ⟨δ, d, fun a b x y ha hb k => ?_⟩
  have := l a ⟨x, h a x ha⟩ b ⟨y, h b y hb⟩ (by rwa [cast])
  rwa [i _ _ (h a x ha), i _ _ (h b y hb), cast] at this

theorem root_uniform {k : ℕ} (k0 : k ≠ 0) : PartialUnary.UniformlyContinuous fun a b : ℚ => 0 ≤ b ∧ b ^ k = a :=
  from_real (r := fun a b : ℝ => 0 ≤ b ∧ b ^ k = a) (fun a x h => ⟨by exact_mod_cast h.1, by exact_mod_cast h.2⟩) (Slopes.root_uniform k0 fun _ _ h => h)
theorem cbrt_uniform : PartialUnary.UniformlyContinuous fun a b : ℚ => b ^ 3 = a :=
  from_real (r := fun a b : ℝ => b ^ 3 = a) (fun a x h => by exact_mod_cast h) (uniform_of fun ε e => ⟨ε ^ 3 / 4, by positivity, fun a b x y ha hb l => by
    subst ha hb; rw [Real.dist_eq] at l ⊢; exact Slopes.cbrt_near e l⟩)
theorem root {k : ℕ} (h : 2 ≤ k) {g : ℚ → ℚ → Prop} (r : ∀ x : ℚ, 0 ≤ x → g (x ^ k) x) : ¬ PartialUnary.Lipschitz g :=
  faster_part (fun n => (1 / (n + 1)) ^ k) (fun _ => 0) (fun n => 1 / (n + 1)) (fun _ => 0) (fun n => r _ (by positivity))
    (fun n => by simpa [show k ≠ 0 by omega] using r 0 le_rfl) fun n => by
    rw [Rat.dist_eq, Rat.dist_eq]; push_cast
    rw [sub_zero, sub_zero, abs_of_pos (by positivity), abs_of_pos (by positivity)]; exact Slopes.squeeze n h

theorem abs : Unary.Lipschitz fun a : ℚ => |a| := lipschitz 1 zero_le_one fun a b => by
  rw [Rat.dist_eq, Rat.dist_eq, one_mul]; push_cast; exact abs_abs_sub_abs_le _ _
private theorem close (n : ℕ) : dist ((n : ℚ) + 1 + 1 / (n + 1)) (n + 1) ≤ 1 / (n + 1) := by
  rw [Rat.dist_eq]; push_cast; rw [add_sub_cancel_left, abs_of_pos (by positivity)]
private theorem gap {k : ℕ} (n : ℕ) (h : ((n : ℝ) + 1) ^ k + 1 ≤ (n + 1 + 1 / (n + 1)) ^ k) : (1 : ℝ) ≤ dist (((n : ℚ) + 1 + 1 / (n + 1)) ^ k) ((n + 1) ^ k) := by
  rw [Rat.dist_eq]; push_cast; exact (by linarith : (1 : ℝ) ≤ _).trans (le_abs_self _)
theorem power {k : ℕ} (h : 2 ≤ k) : ¬ Unary.UniformlyContinuous fun a : ℚ => a ^ k :=
  apart 1 1 one_pos (fun n => n + 1 + 1 / (n + 1)) (fun n => n + 1) close fun n => gap n (by
    have a : (1 : ℝ) ≤ n + 1 := by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    have p : (0 : ℝ) < 1 / (n + 1) := by positivity
    have e : ((n : ℝ) + 1) * (1 / (n + 1)) = 1 := by field_simp
    have b : ∀ j, 1 ≤ j → ((n : ℝ) + 1) ^ j + 1 / (n + 1) ≤ (n + 1 + 1 / (n + 1)) ^ j := fun j l => by
      have := pow_add_pow_le (show (0 : ℝ) ≤ n + 1 by linarith) p.le (show j ≠ 0 by omega)
      induction j, l using Nat.le_induction with
      | base => simp
      | succ j l ih =>
        have i := ih (pow_add_pow_le (by linarith) p.le (by omega))
        have one : (1 : ℝ) ≤ (n + 1) ^ j := one_le_pow₀ a
        rw [pow_succ, pow_succ]
        nlinarith [mul_pos p p, mul_le_mul_of_nonneg_right i (show (0 : ℝ) ≤ n + 1 + 1 / (n + 1) by linarith)]
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    have i := b j (by omega)
    have one : (1 : ℝ) ≤ (n + 1) ^ j := one_le_pow₀ a
    rw [pow_succ, pow_succ]
    nlinarith [mul_le_mul_of_nonneg_right i (show (0 : ℝ) ≤ n + 1 + 1 / (n + 1) by linarith), mul_pos p p])
theorem inv : ¬ PartialUnary.UniformlyContinuous fun a b : ℚ => a ≠ 0 ∧ a⁻¹ = b :=
  apart_part 1 1 one_pos (fun n => 1 / (n + 1)) (fun n => 1 / (n + 2)) (fun n => n + 1) (fun n => n + 2)
    (fun n => ⟨by positivity, by simp⟩) (fun n => ⟨by positivity, by simp⟩) (fun n => by
      rw [Rat.dist_eq]; push_cast
      have a : (1 : ℝ) / (n + 2) ≤ 1 / (n + 1) := one_div_le_one_div_of_le (by positivity) (by linarith)
      have b : (0 : ℝ) < 1 / (n + 2) := by positivity
      rw [abs_of_nonneg (by linarith)]; linarith) fun n => by
      rw [Rat.dist_eq]; push_cast; rw [show (n : ℝ) + 1 - (n + 2) = -1 by ring]; norm_num
theorem gamma : ¬ PartialUnary.Lipschitz fun a b : ℚ => b ≠ 0 ∧ Real.Gamma a = b :=
  faster_part (fun n => (n + 3 : ℕ) + 1) (fun n => (n + 2 : ℕ) + 1) (fun n => (n + 3).factorial) (fun n => (n + 2).factorial)
    (fun n => ⟨by exact_mod_cast (Nat.factorial_pos _).ne', by push_cast; exact_mod_cast Real.Gamma_nat_eq_factorial (n + 3)⟩)
    (fun n => ⟨by exact_mod_cast (Nat.factorial_pos _).ne', by push_cast; exact_mod_cast Real.Gamma_nat_eq_factorial (n + 2)⟩) fun n => by
    rw [Rat.dist_eq, Rat.dist_eq, Nat.factorial_succ (n + 2)]; push_cast
    have : (n + 2 : ℝ) ≤ (n + 2).factorial := by exact_mod_cast Nat.self_le_factorial (n + 2)
    have n0 := (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
    rw [show (n : ℝ) + 3 + 1 - (n + 2 + 1) = 1 by ring, abs_one, mul_one]
    refine lt_of_lt_of_le ?_ (le_abs_self _)
    nlinarith

section
variable {b : ℝ} (h : 2 ≤ b) {q : ℚ} (hq : (q : ℝ) = b)
include h hq
theorem exp_uniform (two : padicValRat 2 q = 1) : PartialUnary.UniformlyContinuous fun a x : ℚ => b ^ (a : ℝ) = x :=
  uniform_of fun ε e => ⟨1, one_pos, fun a c x y ha hc l => by
    obtain ⟨m, rfl⟩ := Exponential.whole h hq two ha
    obtain ⟨n, rfl⟩ := Exponential.whole h hq two hc
    rw [Rat.dist_eq] at l
    have l : |m - n| < 1 := by exact_mod_cast l
    rw [Int.abs_lt_one_iff, sub_eq_zero] at l
    subst l
    have : x = y := by exact_mod_cast ha.symm.trans hc
    rwa [this, dist_self]⟩
omit hq in
private theorem grows (n : ℕ) : (n + 1 : ℝ) ≤ b ^ n := by
  have := one_add_mul_le_pow (show -2 ≤ b - 1 by linarith) n
  rw [add_sub_cancel] at this
  nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
theorem exp : ¬ PartialUnary.Lipschitz fun a x : ℚ => b ^ (a : ℝ) = x :=
  faster_part (fun n => (n + 1 : ℕ)) (fun n => n) (fun n => q ^ (n + 1)) (fun n => q ^ n)
    (fun n => by push_cast; rw [hq]; exact_mod_cast Real.rpow_natCast b (n + 1)) (fun n => by push_cast; rw [hq]; exact Real.rpow_natCast b n) fun n => by
    rw [Rat.dist_eq, Rat.dist_eq]; push_cast
    have g := grows h n
    rw [hq, show (n : ℝ) + 1 - n = 1 by ring, abs_one, mul_one]
    refine lt_of_lt_of_le ?_ (le_abs_self _)
    rw [pow_succ]; nlinarith
theorem log : ¬ PartialUnary.UniformlyContinuous fun a x : ℚ => b ^ (x : ℝ) = a :=
  apart_part 1 1 one_pos (fun n => (q ^ n)⁻¹) (fun n => (q ^ (n + 1))⁻¹) (fun n => -n) (fun n => -(n + 1 : ℕ))
    (fun n => by push_cast; rw [hq, Real.rpow_neg (by linarith), Real.rpow_natCast])
    (fun n => by push_cast; rw [hq, Real.rpow_neg (by linarith)]; congr 1; exact_mod_cast Real.rpow_natCast b (n + 1))
    (fun n => by
      rw [Rat.dist_eq]; push_cast; rw [hq]
      have g := grows h n
      have p : (0 : ℝ) < b ^ n := by positivity
      have m : (b ^ (n + 1))⁻¹ ≤ (b ^ n)⁻¹ := inv_anti₀ p (by rw [pow_succ]; nlinarith)
      have i : (0 : ℝ) < (b ^ (n + 1))⁻¹ := by positivity
      rw [abs_of_nonneg (by linarith), one_div]
      have := inv_anti₀ (show (0 : ℝ) < n + 1 by positivity) g
      linarith) fun n => by
      rw [Rat.dist_eq]; push_cast; rw [show -(n : ℝ) - -(n + 1) = 1 by ring, abs_one]
end

/-- A root is vertical at 0. -/
theorem not_differentiable {k : ℕ} (h : 2 ≤ k) {g : ℚ → ℚ → Prop} (r : ∀ x : ℚ, 0 ≤ x → g (x ^ k) x) : ¬ PartialUnary.Differentiable g := fun ⟨f, i, d⟩ => by
  have z : g 0 0 := by simpa [show k ≠ 0 by omega] using r 0 le_rfl
  obtain ⟨C, c⟩ := (d 0 ⟨0, z⟩).isBigO_sub.isBigOWith
  have c := c.bound
  have t : Filter.Tendsto (fun n : ℕ => (1 / ((n : ℚ) + 1)) ^ k) Filter.atTop (nhdsWithin 0 (PartialUnary.domain g)) :=
    tendsto_nhdsWithin_iff.mpr ⟨by
      have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℚ)).pow k
      rwa [zero_pow (by omega)] at this, Filter.Eventually.of_forall fun n => ⟨_, r _ (by positivity)⟩⟩
  obtain ⟨m, l⟩ := exists_nat_ge C
  obtain ⟨n, e, hn⟩ := ((t.eventually c).and (Filter.eventually_ge_atTop m)).exists
  rw [i _ _ (r _ (by positivity)), i _ _ z, sub_zero, sub_zero, ← dist_zero_right, ← dist_zero_right, Rat.dist_eq, Rat.dist_eq] at e
  push_cast at e
  rw [sub_zero, sub_zero, abs_of_pos (by positivity), abs_of_pos (by positivity)] at e
  have s := Slopes.squeeze n h
  have : C ≤ n := l.trans (by exact_mod_cast hn)
  have p : (0 : ℝ) < (1 / (n + 1)) ^ k := by positivity
  nlinarith [mul_le_mul_of_nonneg_right this p.le]

end Odbas.RationalSlopes
