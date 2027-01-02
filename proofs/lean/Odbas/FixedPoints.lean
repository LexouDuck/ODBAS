import Mathlib.Analysis.SpecialFunctions.Artanh
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.NumberTheory.Real.Irrational
import Odbas.ComplexLogarithms
import Odbas.Hyperbolic
import Odbas.Reals
import Odbas.Twice

/-! Functions with more than one fixed point, and functions with only one. -/

namespace Odbas.FixedPoints

/-- A function that turns the order around crosses the diagonal only once. -/
theorem once {p : ℝ → Prop} {f : ℝ → ℝ} {D : Set ℝ} (m : StrictAntiOn f D) (h : ∀ x, p x → x ∈ D ∧ f x = x) (e : ∃ x, p x) : Unique p := by
  obtain ⟨a, ha⟩ := e
  refine ⟨a, ha, fun b hb => ?_⟩
  obtain ⟨da, ea⟩ := h a ha; obtain ⟨db, eb⟩ := h b hb
  rcases lt_trichotomy a b with l | l | l
  · have := m da db l; linarith
  · exact l.symm
  · have := m db da l; linarith

/-! ### Real numbers -/

open Real
theorem sin_eq {x : ℝ} (h : sin x = x) : x = 0 := by
  rcases lt_trichotomy x 0 with l | l | l
  · have := sin_lt (neg_pos.mpr l); rw [sin_neg] at this; linarith
  · exact l
  · linarith [sin_lt l]
theorem sinh_eq {x : ℝ} (h : sinh x = x) : x = 0 := by
  rcases lt_trichotomy x 0 with l | l | l
  · have := sinh_lt_self_iff.mpr l; linarith
  · exact l
  · have := self_lt_sinh_iff.mpr l; linarith
theorem tanh_eq {x : ℝ} (h : tanh x = x) : x = 0 := by by_contra n; exact Hyperbolic.tanh_ne n h
theorem arctan_eq {x : ℝ} (h : arctan x = x) : x = 0 := by
  have t : tan x = x := by conv_lhs => rw [← h, tan_arctan]
  have a := arctan_lt_pi_div_two x; have b := neg_pi_div_two_lt_arctan x; rw [h] at a b
  rcases lt_trichotomy x 0 with l | l | l
  · have := lt_tan (neg_pos.mpr l) (by linarith); rw [tan_neg] at this; linarith
  · exact l
  · have := lt_tan l a; linarith
theorem cos_unique : Unique fun x => cos x = x := by
  refine once (f := cos) (D := Set.Icc 0 π) strictAntiOn_cos (fun x h => ⟨?_, h⟩) ?_
  · have l : x ≤ 1 := h ▸ cos_le_one x
    have g : -1 ≤ x := h ▸ neg_one_le_cos x
    have : 0 < cos x := cos_pos_of_mem_Ioo ⟨by linarith [pi_gt_three], by linarith [pi_gt_three]⟩
    exact ⟨by linarith, by linarith [pi_gt_three]⟩
  · obtain ⟨x, _, hx⟩ := intermediate_value_Icc' (f := fun x => cos x - x) zero_le_one
      (continuous_cos.sub continuous_id).continuousOn
      (show (0 : ℝ) ∈ Set.Icc _ _ by constructor <;> simp [cos_le_one])
    exact ⟨x, sub_eq_zero.mp hx⟩
theorem arccot_strictAnti : StrictAnti Reals.arccot := fun _ _ h => by
  have := arctan_strictMono h; unfold Reals.arccot; linarith

/-- Besides 1, there is one between 3 and 4. -/
theorem gamma_second : ∃ x, x ≠ 1 ∧ Gamma x ≠ 0 ∧ Gamma x = x := by
  have c : ContinuousOn (fun x => Gamma x - x) (Set.Icc 3 4) := fun x h =>
    ((differentiableAt_Gamma fun m e => by have := h.1; have : (0 : ℝ) ≤ m := m.cast_nonneg; linarith).continuousAt.sub
      continuousAt_id).continuousWithinAt
  have g3 : Gamma 3 = 2 := by rw [show (3 : ℝ) = (2 : ℕ) + 1 by norm_num, Gamma_nat_eq_factorial]; norm_num [Nat.factorial]
  have g4 : Gamma 4 = 6 := by rw [show (4 : ℝ) = (3 : ℕ) + 1 by norm_num, Gamma_nat_eq_factorial]; norm_num [Nat.factorial]
  obtain ⟨x, h, e⟩ := intermediate_value_Icc (by norm_num) c (show (0 : ℝ) ∈ Set.Icc _ _ from ⟨by rw [g3]; norm_num, by rw [g4]; norm_num⟩)
  have e : Gamma x = x := sub_eq_zero.mp e
  exact ⟨x, by linarith [h.1], by rw [e]; linarith [h.1], e⟩
/-- At 0, erf goes up faster than the diagonal, and then ends below it. -/
theorem erf_second : ∃ x, x ≠ 0 ∧ Reals.erf x = x := by
  have d := Reals.erf_hasDerivAt 0
  have s : 1 < 2 / √π * Real.exp (-(0 : ℝ) ^ 2) := by
    have : √π < 2 := by rw [sqrt_lt' two_pos]; linarith [pi_lt_four]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, neg_zero, Real.exp_zero, mul_one]
    rwa [lt_div_iff₀ (sqrt_pos.mpr pi_pos), one_mul]
  have near := (hasDerivAt_iff_tendsto_slope.mp d).eventually (lt_mem_nhds s)
  have near : ∀ᶠ x in nhdsWithin 0 (Set.Ioi (0 : ℝ)), 1 < slope Reals.erf 0 x := near.filter_mono (nhdsWithin_mono _ fun x h => (Set.mem_Ioi.mp h).ne')
  obtain ⟨y, hy, y0, y1⟩ := (near.and (Ioo_mem_nhdsGT (show (0 : ℝ) < 3 by norm_num))).exists
  rw [slope_def_field, Reals.erf_zero, sub_zero, sub_zero, lt_div_iff₀ y0, one_mul] at hy
  obtain ⟨x, h, e⟩ := intermediate_value_Icc' y1.le (f := fun x => Reals.erf x - x)
    (Reals.erf_smooth.continuous.sub continuous_id).continuousOn
    (show (0 : ℝ) ∈ Set.Icc _ _ from ⟨by have := Reals.erf_lt 3; show Reals.erf 3 - 3 ≤ 0; linarith, by show 0 ≤ Reals.erf y - y; linarith⟩)
  exact ⟨x, by linarith [h.1], sub_eq_zero.mp e⟩
/-- tan x = x, a little before 3π/2. -/
theorem tan_second : ∃ x, x ≠ 0 ∧ cos x ≠ 0 ∧ tan x = x := by
  have c : ContinuousOn (fun x => sin x - x * cos x) (Set.Icc π (3 * π / 2)) := by fun_prop
  have z : cos (3 * π / 2) = 0 := by rw [show 3 * π / 2 = π / 2 + π by ring, cos_add_pi]; simp
  have w : sin (3 * π / 2) = -1 := by rw [show 3 * π / 2 = π / 2 + π by ring, sin_add_pi]; simp
  obtain ⟨x, h, e⟩ := intermediate_value_Icc' (by linarith [pi_pos]) c
    (show (0 : ℝ) ∈ Set.Icc _ _ from ⟨by simp only [z, w]; norm_num, by simp [pi_pos.le]⟩)
  have e : sin x = x * cos x := sub_eq_zero.mp e
  have n : cos x ≠ 0 := fun k => by have := sin_sq_add_cos_sq x; rw [e, k] at this; norm_num at this
  exact ⟨x, by linarith [h.1, pi_pos], n, by rw [tan_eq_sin_div_cos, e, mul_div_cancel_right₀ _ n]⟩
/-- 1/cos x = x, between −π and −π/2. -/
theorem sec_second : ∃ x < 0, cos x ≠ 0 ∧ (cos x)⁻¹ = x := by
  have c : ContinuousOn (fun x => x * cos x) (Set.Icc (-π) (-(π / 2))) := by fun_prop
  obtain ⟨x, h, e⟩ := intermediate_value_Icc' (by linarith [pi_pos]) c
    (show (1 : ℝ) ∈ Set.Icc _ _ from ⟨by simp, by simp; linarith [pi_gt_three]⟩)
  have e : x * cos x = 1 := e
  exact ⟨x, by linarith [h.2, pi_pos], right_ne_zero_of_mul_eq_one e, (eq_inv_of_mul_eq_one_left e).symm⟩

/-! ### Complex numbers -/

/-- A fixed point that is not real comes with another: its conjugate. -/
theorem conj {f : ℂ → ℂ → Prop} {z : ℂ} (h : f z z) (i : z.im ≠ 0) (c : f (star z) (star z)) : ¬ Unique fun x => f x x :=
  Twice.two z (star z) h c fun e => i (by have := congrArg Complex.im e; simp at this; linarith)

open ComplexLogarithms in
theorem log {c : ℝ} (c1 : 0.69 < c) (c2 : c < 2.32) : ∃ z : ℂ, z.im ≠ 0 ∧ L c z z ∧ L c (star z) (star z) := by
  obtain ⟨z, n, e⟩ := fixed c1 c2
  have c0 : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
  have x : Complex.exp (z * c) = z := by rw [← (div_eq_iff c0).mp e, Complex.exp_log n]
  have i : z.im ≠ 0 := fun i => by
    obtain ⟨r, rfl⟩ : ∃ r : ℝ, z = r := ⟨z.re, Complex.ext rfl (by simpa using i)⟩
    rw [← Complex.ofReal_mul, ← Complex.ofReal_exp, Complex.ofReal_inj] at x
    have r0 : 0 < r := x ▸ Real.exp_pos _
    have := Real.quadratic_le_exp_of_nonneg (x := r * c) (by positivity)
    have : r * 0.69 < r * c := mul_lt_mul_of_pos_left c1 r0
    nlinarith [sq_nonneg (r - 1.3)]
  refine ⟨z, i, ⟨n, e⟩, star_ne_zero.mpr n, ?_⟩
  have := Complex.log_conj z fun h => i (Complex.arg_eq_pi_iff.mp h).2
  show Complex.log ((starRingEnd ℂ) z) / c = (starRingEnd ℂ) z
  conv_rhs => rw [← e, map_div₀, Complex.conj_ofReal, ← this]

theorem cosh_ge {x : ℝ} (h : 0 ≤ x) : 1 + x ^ 2 / 2 ≤ Real.cosh x := by
  have e : Real.cosh x = 2 * sinh (x / 2) ^ 2 + 1 := by
    have := cosh_two_mul (x / 2); rw [mul_div_cancel₀ _ two_ne_zero, cosh_sq] at this; linarith
  have := self_le_sinh_iff.mpr (show 0 ≤ x / 2 by linarith)
  rw [e]; nlinarith

/-- t > 3 is the cosh of some x, for which the sinh is still more than √2 x. -/
private theorem wide {t : ℝ} (h : 3 < t) : arcosh t < √2 / 2 * sinh (arcosh t) := by
  have a := cosh_arcosh (show 1 ≤ t by linarith)
  have b := arcosh_nonneg (show 1 ≤ t by linarith)
  have c := cosh_sq (arcosh t)
  have d : 1 + arcosh t ^ 2 / 2 ≤ cosh (arcosh t) := cosh_ge b
  have s : 0 ≤ sinh (arcosh t) := sinh_nonneg_iff.mpr b
  refine lt_of_pow_lt_pow_left₀ 2 (by positivity) ?_
  rw [mul_pow, div_pow, sq_sqrt zero_le_two]; rw [a] at c d
  nlinarith

/-- x + i y with sinh x cos y = x and cosh x sin y = y, for y between 9π/4 and 5π/2. -/
theorem sinh_second : ∃ z : ℂ, z ≠ 0 ∧ Complex.sinh z = z := by
  have p := pi_gt_three
  have p' := pi_lt_four
  let x (y : ℝ) : ℝ := arcosh (y / sin y)
  have pos {y : ℝ} (h : y ∈ Set.Icc (9 * π / 4) (5 * π / 2)) : 0 < sin y := by
    rw [← sin_sub_two_pi]; exact sin_pos_of_pos_of_lt_pi (by linarith [h.1]) (by linarith [h.2])
  have big {y : ℝ} (h : y ∈ Set.Icc (9 * π / 4) (5 * π / 2)) : 3 < y / sin y := by
    rw [lt_div_iff₀ (pos h)]; nlinarith [sin_le_one y, h.1]
  have cx : ContinuousOn x (Set.Icc (9 * π / 4) (5 * π / 2)) :=
    continuousOn_arcosh.comp (continuousOn_id.div continuous_sin.continuousOn fun y h => (pos h).ne') fun y h =>
      Set.mem_Ici.mpr (by linarith [big h])
  have c : ContinuousOn (fun y => Real.sinh (x y) * cos y - x y) (Set.Icc (9 * π / 4) (5 * π / 2)) :=
    ((continuous_sinh.comp_continuousOn cx).mul continuous_cos.continuousOn).sub cx
  have low : Real.sinh (x (5 * π / 2)) * cos (5 * π / 2) - x (5 * π / 2) ≤ 0 := by
    have : cos (5 * π / 2) = 0 := by rw [← cos_sub_two_pi, show 5 * π / 2 - 2 * π = π / 2 by ring, cos_pi_div_two]
    rw [this, mul_zero, zero_sub, neg_nonpos]
    exact arcosh_nonneg (by linarith [big (y := 5 * π / 2) ⟨by linarith, le_rfl⟩])
  have high : 0 ≤ Real.sinh (x (9 * π / 4)) * cos (9 * π / 4) - x (9 * π / 4) := by
    have : cos (9 * π / 4) = √2 / 2 := by rw [← cos_sub_two_pi, show 9 * π / 4 - 2 * π = π / 4 by ring, cos_pi_div_four]
    have := wide (big (y := 9 * π / 4) ⟨le_rfl, by linarith⟩)
    rw [‹cos _ = _›, mul_comm]; exact sub_nonneg.mpr this.le
  obtain ⟨y, h, k⟩ := intermediate_value_Icc' (by linarith) c ⟨low, high⟩
  have k : Real.sinh (x y) * cos y = x y := sub_eq_zero.mp k
  have l : Real.cosh (x y) * sin y = y := by
    rw [cosh_arcosh (by linarith [big h]), div_mul_cancel₀ _ (pos h).ne']
  refine ⟨x y + y * Complex.I, fun e => ?_, ?_⟩
  · have := congrArg Complex.im e; simp at this; linarith [h.1]
  · rw [Complex.sinh_add, Complex.cosh_mul_I, Complex.sinh_mul_I, ← mul_assoc]
    exact_mod_cast congrArg₂ (fun a b : ℝ => (a + b * Complex.I : ℂ)) k l
theorem sin_second : ∃ z : ℂ, z ≠ 0 ∧ Complex.sin z = z := by
  obtain ⟨z, n, h⟩ := sinh_second
  refine ⟨z * Complex.I, mul_ne_zero n Complex.I_ne_zero, ?_⟩
  rw [Complex.sin_mul_I, h]

/-- x + i y with cos x cosh y = x and − sin x sinh y = y, for x between 7π/4 and 2π. -/
theorem cos_second : ∃ z : ℂ, z.im ≠ 0 ∧ Complex.cos z = z := by
  have p := pi_gt_three
  let y (x : ℝ) : ℝ := arcosh (x / cos x)
  have pos {x : ℝ} (h : x ∈ Set.Icc (7 * π / 4) (2 * π)) : 0 < cos x := by
    rw [← cos_sub_two_pi]; exact cos_pos_of_mem_Ioo ⟨by linarith [h.1], by linarith [h.2]⟩
  have big {x : ℝ} (h : x ∈ Set.Icc (7 * π / 4) (2 * π)) : 3 < x / cos x := by
    rw [lt_div_iff₀ (pos h)]; nlinarith [cos_le_one x, h.1]
  have cy : ContinuousOn y (Set.Icc (7 * π / 4) (2 * π)) :=
    continuousOn_arcosh.comp (continuousOn_id.div continuous_cos.continuousOn fun y h => (pos h).ne') fun y h =>
      Set.mem_Ici.mpr (by linarith [big h])
  have c : ContinuousOn (fun x => -(sin x * Real.sinh (y x)) - y x) (Set.Icc (7 * π / 4) (2 * π)) :=
    (continuous_sin.continuousOn.mul (continuous_sinh.comp_continuousOn cy)).neg.sub cy
  have low : -(sin (2 * π) * Real.sinh (y (2 * π))) - y (2 * π) ≤ 0 := by
    rw [sin_two_pi, zero_mul, neg_zero, zero_sub, neg_nonpos]
    exact arcosh_nonneg (by linarith [big (x := 2 * π) ⟨by linarith, le_rfl⟩])
  have high : 0 ≤ -(sin (7 * π / 4) * Real.sinh (y (7 * π / 4))) - y (7 * π / 4) := by
    have : sin (7 * π / 4) = -(√2 / 2) := by
      rw [← sin_sub_two_pi, show 7 * π / 4 - 2 * π = -(π / 4) by ring, sin_neg, sin_pi_div_four]
    have := wide (big (x := 7 * π / 4) ⟨le_rfl, by linarith⟩)
    rw [‹sin _ = _›, neg_mul, neg_neg]; exact sub_nonneg.mpr this.le
  obtain ⟨x, h, k⟩ := intermediate_value_Icc' (by linarith) c ⟨low, high⟩
  have k : -(sin x * Real.sinh (y x)) = y x := sub_eq_zero.mp k
  have l : cos x * Real.cosh (y x) = x := by
    rw [cosh_arcosh (by linarith [big h]), mul_div_cancel₀ _ (pos h).ne']
  refine ⟨x + y x * Complex.I, ?_, ?_⟩
  · have := arcosh_pos (show 1 < x / cos x by linarith [big h])
    simp; exact this.ne'
  · rw [Complex.cos_add, Complex.cos_mul_I, Complex.sin_mul_I, ← mul_assoc, sub_eq_add_neg, ← neg_mul]
    exact_mod_cast congrArg₂ (fun a b : ℝ => (a + b * Complex.I : ℂ)) l k

end Odbas.FixedPoints
