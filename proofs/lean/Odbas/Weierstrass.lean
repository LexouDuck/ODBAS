import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Order.IntermediateValue

/-! Weierstrass's function: a sum of waves, each one half as high as the previous one, and 13 times
narrower, so that it is 6.5 times steeper. -/

namespace Odbas

/-- cos(πx) + cos(13πx)/2 + cos(13²πx)/4 + … -/
noncomputable def weierstrass (x : ℝ) : ℝ := ∑' n : ℕ, (1 / 2) ^ n * Real.cos (13 ^ n * (Real.pi * x))

namespace Weierstrass
open Filter Topology

theorem small (n : ℕ) (x : ℝ) : ‖((1 : ℝ) / 2) ^ n * Real.cos (13 ^ n * (Real.pi * x))‖ ≤ (1 / 2) ^ n := by
  rw [norm_mul, norm_pow, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  exact mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)
theorem waves (x : ℝ) : Summable fun n : ℕ => ((1 : ℝ) / 2) ^ n * Real.cos (13 ^ n * (Real.pi * x)) :=
  .of_norm_bounded summable_geometric_two fun n => small n x
theorem range (x : ℝ) : |weierstrass x| ≤ 2 := by
  rw [← tsum_geometric_two]
  exact tsum_of_norm_bounded summable_geometric_two.hasSum fun n => small n x
theorem continuous : Continuous weierstrass :=
  continuous_tsum (fun n => by fun_prop) summable_geometric_two small

theorem even (x : ℝ) : weierstrass (-x) = weierstrass x := by simp only [weierstrass, mul_neg, Real.cos_neg]
/-- Half a turn of the first wave is 13ⁿ half turns of the n-th one: an odd number of them. -/
theorem half_turn (n : ℕ) (x : ℝ) : Real.cos (13 ^ n * (Real.pi * (x + 1))) = -Real.cos (13 ^ n * (Real.pi * x)) := by
  have o : Odd (13 ^ n) := Odd.pow (by decide)
  have := Real.cos_add_nat_mul_pi (13 ^ n * (Real.pi * x)) (13 ^ n)
  rw [o.neg_one_pow] at this
  push_cast at this
  rw [show (13 : ℝ) ^ n * (Real.pi * (x + 1)) = 13 ^ n * (Real.pi * x) + 13 ^ n * Real.pi by ring, this]; ring
theorem opposite (x : ℝ) : weierstrass (x + 1) = -weierstrass x := by
  simp only [weierstrass, half_turn, mul_neg, tsum_neg]
theorem turn (x : ℝ) : weierstrass (x + 2) = weierstrass x := by
  rw [show x + 2 = x + 1 + 1 by ring, opposite, opposite, neg_neg]
theorem zero : weierstrass 0 = 2 := by
  simp only [weierstrass, mul_zero, Real.cos_zero, mul_one]; exact tsum_geometric_two
theorem one : weierstrass 1 = -2 := by have := opposite 0; rwa [zero_add, zero] at this
theorem two : weierstrass 2 = 2 := by have := turn 0; rwa [zero_add, zero] at this
theorem neg_two : weierstrass (-2) = 2 := by rw [even, two]
/-- It goes from 2 to −2, and so by 1. -/
theorem reaches_one : ∃ x, weierstrass x = 1 := by
  have m : (1 : ℝ) ∈ Set.Icc (weierstrass 1) (weierstrass 0) := ⟨by rw [one]; norm_num, by rw [zero]; norm_num⟩
  obtain ⟨x, _, h⟩ := intermediate_value_Icc' (zero_le_one' ℝ) continuous.continuousOn m; exact ⟨x, h⟩

/-- For each x and each m, there is a z, next to x, whose height is very different for its distance. In
units of 1/13ᵐ, z is the second whole number from x on, so that all the waves from the m-th one on are at
a top or at a bottom there, and are not on this side at x. The first m waves are not steep enough to
make up for it. -/
theorem steep (x : ℝ) (m : ℕ) : ∃ z, 0 < z - x ∧ z - x ≤ 3 / 2 / 13 ^ m ∧
    0.09 * 6.5 ^ m * (z - x) ≤ |weierstrass z - weierstrass x| := by
  have b0 : (0 : ℝ) < 13 ^ m := by positivity
  let k := round (13 ^ m * x)
  let s := 13 ^ m * x - k
  have s2 : |s| ≤ 1 / 2 := abs_sub_round _
  have ⟨s3, s4⟩ := abs_le.mp s2
  let z : ℝ := (k + 1) / 13 ^ m
  have zx : z - x = (1 - s) / 13 ^ m := by
    rw [eq_div_iff b0.ne', sub_mul, div_mul_cancel₀ _ b0.ne']; ring
  have pos : 0 < z - x := by rw [zx]; exact div_pos (by linarith) b0
  have near : z - x ≤ 3 / 2 / 13 ^ m := by rw [zx]; exact div_le_div_of_nonneg_right (by linarith) b0.le
  refine ⟨z, pos, near, ?_⟩
  let d (n : ℕ) : ℝ := (1 / 2) ^ n * Real.cos (13 ^ n * (Real.pi * z)) - (1 / 2) ^ n * Real.cos (13 ^ n * (Real.pi * x))
  have sd : Summable d := (waves z).sub (waves x)
  have split : weierstrass z - weierstrass x = ∑ n ∈ Finset.range m, d n + ∑' n, d (n + m) := by
    rw [sd.sum_add_tsum_nat_add, weierstrass, weierstrass, ← (waves z).tsum_sub (waves x)]
  -- the first waves
  have first : |∑ n ∈ Finset.range m, d n| ≤ Real.pi * (z - x) * (6.5 ^ m / 5.5) := by
    have each (n : ℕ) : |d n| ≤ Real.pi * (z - x) * 6.5 ^ n := by
      have c := Real.abs_cos_sub_cos_le (13 ^ n * (Real.pi * z)) (13 ^ n * (Real.pi * x))
      have e : 13 ^ n * (Real.pi * z) - 13 ^ n * (Real.pi * x) = 13 ^ n * (Real.pi * (z - x)) := by ring
      rw [e, abs_of_nonneg (mul_nonneg (by positivity) (mul_nonneg Real.pi_pos.le pos.le))] at c
      have : d n = (1 / 2) ^ n * (Real.cos (13 ^ n * (Real.pi * z)) - Real.cos (13 ^ n * (Real.pi * x))) := by
        simp only [d]; ring
      rw [this, abs_mul, abs_of_pos (by positivity)]
      calc _ ≤ (1 / 2) ^ n * (13 ^ n * (Real.pi * (z - x))) := mul_le_mul_of_nonneg_left c (by positivity)
        _ = Real.pi * (z - x) * 6.5 ^ n := by
          rw [show (6.5 : ℝ) = 1 / 2 * 13 by norm_num, mul_pow]; ring
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun n _ => each n).trans ?_)
    rw [← Finset.mul_sum, geom_sum_eq (by norm_num)]
    refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg Real.pi_pos.le pos.le)
    rw [show (6.5 : ℝ) - 1 = 5.5 by norm_num]
    exact div_le_div_of_nonneg_right (by linarith) (by norm_num)
  -- the others, that all go to the same side
  have last : (1 / 2) ^ m ≤ |∑' n, d (n + m)| := by
    have form (n : ℕ) : d (n + m) = (-1) ^ (k + 1) * ((1 / 2) ^ (n + m) * (1 + Real.cos (13 ^ n * (Real.pi * s)))) := by
      have o : Odd ((13 : ℤ) ^ n) := Odd.pow (by decide)
      have at_z : Real.cos (13 ^ (n + m) * (Real.pi * z)) = (-1) ^ (k + 1) := by
        have : 13 ^ (n + m) * (Real.pi * z) = ((13 ^ n * (k + 1) : ℤ) : ℝ) * Real.pi := by
          push_cast; rw [pow_add]; simp only [z]; field_simp
        rw [this, Real.cos_int_mul_pi, zpow_mul, o.neg_one_zpow]
      have at_x : Real.cos (13 ^ (n + m) * (Real.pi * x)) = -(-1) ^ (k + 1) * Real.cos (13 ^ n * (Real.pi * s)) := by
        have : 13 ^ (n + m) * (Real.pi * x) = 13 ^ n * (Real.pi * s) + ((13 ^ n * k : ℤ) : ℝ) * Real.pi := by
          push_cast; rw [pow_add]; simp only [s]; ring
        rw [this, Real.cos_add_int_mul_pi, zpow_mul, o.neg_one_zpow, zpow_add_one₀ (by norm_num)]; ring
      simp only [d]; rw [at_z, at_x]; ring
    have cos1 (n : ℕ) := Real.neg_one_le_cos (13 ^ n * (Real.pi * s))
    have t : Summable fun n => ((1 : ℝ) / 2) ^ (n + m) * (1 + Real.cos (13 ^ n * (Real.pi * s))) := by
      have := ((summable_nat_add_iff m).mpr sd).mul_left ((-1) ^ (k + 1) : ℝ)
      refine this.congr fun n => ?_
      rw [form, ← mul_assoc, ← mul_zpow]; simp
    have u : |((-1) ^ (k + 1) : ℝ)| = 1 := by rw [abs_zpow]; simp
    simp only [form]
    rw [tsum_mul_left, abs_mul, u, one_mul]
    refine le_trans ?_ (le_abs_self _)
    refine le_trans ?_ (t.le_tsum 0 fun n _ => mul_nonneg (by positivity) (by linarith [cos1 n]))
    have c : 0 ≤ Real.cos (Real.pi * s) := by
      have := Real.pi_pos
      exact Real.cos_nonneg_of_mem_Icc ⟨by nlinarith, by nlinarith⟩
    rw [zero_add, pow_zero, one_mul]
    exact le_mul_of_one_le_right (by positivity) (by linarith)
  have scale : 2 / 3 * 6.5 ^ m * (z - x) ≤ (1 / 2) ^ m := by
    calc _ ≤ 2 / 3 * 6.5 ^ m * (3 / 2 / 13 ^ m) := mul_le_mul_of_nonneg_left near (by positivity)
      _ = (1 / 2) ^ m := by
        rw [show (6.5 : ℝ) = 1 / 2 * 13 by norm_num, mul_pow]; field_simp
  have tri : |∑' n, d (n + m)| ≤ |weierstrass z - weierstrass x| + |∑ n ∈ Finset.range m, d n| := by
    have := abs_sub (weierstrass z - weierstrass x) (∑ n ∈ Finset.range m, d n)
    rwa [split, add_sub_cancel_left, ← split] at this
  have q : 0 < 6.5 ^ m * (z - x) := mul_pos (by positivity) pos
  have r : Real.pi * (z - x) * (6.5 ^ m / 5.5) ≤ 3.15 / 5.5 * (6.5 ^ m * (z - x)) := by
    have := Real.pi_lt_d2
    rw [show Real.pi * (z - x) * (6.5 ^ m / 5.5) = Real.pi / 5.5 * (6.5 ^ m * (z - x)) by ring]
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right this.le (by norm_num)) q.le
  linarith

/-- If there was a slope, the heights near x could not differ by more than some number of times the
distances. -/
theorem nowhere (x : ℝ) : ¬ DifferentiableAt ℝ weierstrass x := fun h => by
  obtain ⟨C, hC⟩ := h.isBigO_sub.bound
  choose z z0 z1 z2 using steep x
  have t : Tendsto z atTop (𝓝 x) := by
    have p : Tendsto (fun m : ℕ => x + 3 / 2 / (13 : ℝ) ^ m) atTop (𝓝 (x + 0)) :=
      tendsto_const_nhds.add (tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt (by norm_num)))
    rw [add_zero] at p
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds p (fun m => by linarith [z0 m]) fun m => by
      linarith [z1 m]
  have big : Tendsto (fun m : ℕ => (0.09 : ℝ) * 6.5 ^ m) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num)).const_mul_atTop (by norm_num)
  obtain ⟨m, h, l⟩ := ((t.eventually hC).and (big.eventually_gt_atTop C)).exists
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (z0 m)] at h
  exact (mul_lt_mul_of_pos_right l (z0 m)).not_ge ((z2 m).trans h)

end Weierstrass
end Odbas
