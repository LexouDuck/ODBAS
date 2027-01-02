import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Analysis.SpecialFunctions.Arsinh
import Mathlib.Analysis.SpecialFunctions.Arcosh
import Mathlib.Analysis.SpecialFunctions.Artanh
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Topology.UniformSpace.HeineCantor
import Odbas.Steepness
import Odbas.Reals
import Odbas.Gamma
import Odbas.Flat
import Odbas.Cantor
import Odbas.Weierstrass

/-! How steep the usual functions on ℝ are. -/

namespace Odbas.Slopes
open Filter Topology Steepness

/-- A function with a slope that stays below `K` is Lipschitz. -/
theorem of_deriv {f f' : ℝ → ℝ} (K : ℝ) (k0 : 0 ≤ K) (h : ∀ x, HasDerivAt f (f' x) x) (b : ∀ x, |f' x| ≤ K) : Unary.Lipschitz f :=
  ⟨⟨K, k0⟩, lipschitzWith_of_nnnorm_deriv_le (fun x => (h x).differentiableAt) fun x => by rw [(h x).deriv]; exact b x⟩

theorem sin : Unary.Lipschitz Real.sin := ⟨1, Real.lipschitzWith_sin⟩
theorem cos : Unary.Lipschitz Real.cos := ⟨1, Real.lipschitzWith_cos⟩
theorem arctan : Unary.Lipschitz Real.arctan := of_deriv 1 zero_le_one Real.hasDerivAt_arctan fun x => by
  have : 1 ≤ 1 + x ^ 2 := by nlinarith [sq_nonneg x]
  rw [abs_of_nonneg (by positivity), div_le_one (by positivity)]; exact this
theorem arccot : Unary.Lipschitz Reals.arccot := by
  obtain ⟨K, h⟩ := arctan
  refine ⟨K, LipschitzWith.of_dist_le_mul fun a b => ?_⟩
  have := h.dist_le_mul a b
  rw [Real.dist_eq] at this ⊢
  rwa [Reals.arccot, Reals.arccot, show Real.pi / 2 - Real.arctan a - (Real.pi / 2 - Real.arctan b) = -(Real.arctan a - Real.arctan b) by ring, abs_neg]
theorem arsinh : Unary.Lipschitz Real.arsinh := of_deriv 1 zero_le_one Real.hasDerivAt_arsinh fun x => by
  have : 1 ≤ √(1 + x ^ 2) := Real.one_le_sqrt.mpr (by nlinarith [sq_nonneg x])
  rw [abs_of_nonneg (by positivity)]; exact inv_le_one_of_one_le₀ this
theorem tanh : Unary.Lipschitz Real.tanh := by
  have e : Real.tanh = fun x => Real.sinh x / Real.cosh x := funext Real.tanh_eq_sinh_div_cosh
  rw [e]
  refine of_deriv 1 zero_le_one (fun x => (Real.hasDerivAt_sinh x).div (Real.hasDerivAt_cosh x) (Real.cosh_pos x).ne') fun x => ?_
  have c := Real.one_le_cosh x
  have i : Real.cosh x * Real.cosh x - Real.sinh x * Real.sinh x = 1 := by have := Real.cosh_sq x; nlinarith
  rw [i, abs_of_nonneg (by positivity), div_le_one (by positivity)]; nlinarith
theorem erf : Unary.Lipschitz Reals.erf := of_deriv _ Reals.scale_pos.le Reals.erf_hasDerivAt fun x => by
  rw [abs_of_nonneg (by have := Reals.scale_pos; positivity)]
  exact mul_le_of_le_one_right Reals.scale_pos.le (Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg x]))
theorem flat : Unary.Lipschitz Odbas.flat := by
  have d : Differentiable ℝ Odbas.flat := (Flat.smooth (n := 1)).differentiable (by norm_num)
  refine of_deriv 6 (by norm_num) (fun x => (d x).hasDerivAt) fun x => ?_
  rcases eq_or_ne x 0 with rfl | n
  · have : IsLocalMin Odbas.flat 0 := Eventually.of_forall fun y => by rw [Flat.zero]; exact Flat.nonneg y
    rw [this.deriv_eq_zero]; norm_num
  · have h : HasDerivAt (fun y : ℝ => Real.exp (-1 / y ^ 2)) (Real.exp (-1 / x ^ 2) * (2 / x ^ 3)) x := by
      have a : HasDerivAt (fun y : ℝ => -1 / y ^ 2) (2 / x ^ 3) x := by
        have := ((hasDerivAt_const x (-1 : ℝ)).div (hasDerivAt_pow 2 x) (pow_ne_zero 2 n))
        convert this using 1; field_simp; norm_num
      exact a.exp
    have e : Odbas.flat =ᶠ[𝓝 x] fun y : ℝ => Real.exp (-1 / y ^ 2) := (isOpen_ne.eventually_mem n).mono fun y k => Flat.ne k
    rw [(h.congr_of_eventuallyEq e).deriv]
    let t := |x|⁻¹
    have t0 : 0 < t := by positivity
    have u : -1 / x ^ 2 = -t ^ 2 := by show _ = -(|x|⁻¹) ^ 2; rw [inv_pow, sq_abs]; ring
    have v : |2 / x ^ 3| = 2 * t ^ 3 := by show _ = 2 * (|x|⁻¹) ^ 3; rw [abs_div, abs_pow, abs_two, inv_pow]; rfl
    rw [abs_mul, v, u, abs_of_pos (Real.exp_pos _), Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _)]
    have q := Real.quadratic_le_exp_of_nonneg (show 0 ≤ t ^ 2 by positivity)
    nlinarith [sq_nonneg (t ^ 2 - t), sq_nonneg (t - 1), sq_nonneg (t ^ 2 - 1), sq_nonneg t]

theorem weierstrass_uniform : Unary.UniformlyContinuous weierstrass := by
  have wave (n : ℕ) : UniformContinuous fun x : ℝ => ((1 : ℝ) / 2) ^ n * Real.cos (13 ^ n * (Real.pi * x)) :=
    (Real.uniformContinuous_const_mul (x := ((1 : ℝ) / 2) ^ n)).comp (Real.lipschitzWith_cos.uniformContinuous.comp
      ((Real.uniformContinuous_const_mul (x := (13 : ℝ) ^ n)).comp (Real.uniformContinuous_const_mul (x := Real.pi))))
  have all (N : Finset ℕ) : UniformContinuous fun x : ℝ => ∑ n ∈ N, ((1 : ℝ) / 2) ^ n * Real.cos (13 ^ n * (Real.pi * x)) := by
    classical
    induction N using Finset.induction_on with
    | empty => simpa using uniformContinuous_const
    | insert a N h ih => simp only [Finset.sum_insert h]; exact (wave a).add ih
  exact (tendstoUniformly_tsum_nat (summable_geometric_of_lt_one (by norm_num) (by norm_num)) Weierstrass.small).uniformContinuous
    (Frequently.of_forall fun N => all _)
theorem weierstrass : ¬ Unary.Lipschitz weierstrass := not_lipschitz fun K k0 => by
  obtain ⟨m, k⟩ := ((tendsto_pow_atTop_atTop_of_one_lt (show (1 : ℝ) < 6.5 by norm_num)).eventually_gt_atTop (K / 0.09)).exists
  obtain ⟨z, a, _, c⟩ := Weierstrass.steep 0 m
  refine ⟨z, 0, ?_⟩
  rw [Real.dist_eq, Real.dist_eq, abs_of_pos a]
  rw [div_lt_iff₀ (by norm_num)] at k
  exact (mul_lt_mul_of_pos_right (by linarith) a).trans_le c

theorem cantor_uniform : Unary.UniformlyContinuous cantor := Metric.uniformContinuous_iff.mpr fun ε e => by
  obtain ⟨n, k⟩ := exists_pow_lt_of_lt_one e (show (1 : ℝ) / 2 < 1 by norm_num)
  refine ⟨(1 / 3) ^ n, by positivity, fun {a b} h => ?_⟩
  rw [Real.dist_eq] at h ⊢
  rcases le_total a b with l | l
  · rw [abs_sub_comm] at h ⊢
    rw [abs_of_nonneg (sub_nonneg.mpr (Cantor.mono l))]; rw [abs_of_nonneg (sub_nonneg.mpr l)] at h
    exact (Cantor.climb n a b l h.le).trans_lt k
  · rw [abs_of_nonneg (sub_nonneg.mpr (Cantor.mono l))]; rw [abs_of_nonneg (sub_nonneg.mpr l)] at h
    exact (Cantor.climb n b a l h.le).trans_lt k
theorem cantor : ¬ Unary.Lipschitz cantor := faster (fun n => (1 / 3) ^ (2 * n)) (fun _ => 0) fun n => by
  have b := one_add_mul_le_pow (show (-2 : ℝ) ≤ 1 / 2 by norm_num) (2 * n)
  rw [Real.dist_eq, Real.dist_eq, sub_zero, Cantor.zero, sub_zero, Cantor.power, abs_of_pos (by positivity), abs_of_pos (by positivity)]
  have e : ((1 : ℝ) / 2) ^ (2 * n) = (1 + 1 / 2) ^ (2 * n) * (1 / 3) ^ (2 * n) := by rw [← mul_pow]; norm_num
  rw [e]; refine mul_lt_mul_of_pos_right ?_ (by positivity); push_cast at b; linarith

/-! Numbers whose powers are close are close themselves. -/

theorem root_uniform {k : ℕ} (k0 : k ≠ 0) {g : ℝ → ℝ → Prop} (h : ∀ a x, g a x → 0 ≤ x ∧ x ^ k = a) : PartialUnary.UniformlyContinuous g :=
  uniform_of fun ε e => ⟨ε ^ k, by positivity, fun a b x y ha hb l => by
    obtain ⟨x0, rfl⟩ := h a x ha
    obtain ⟨y0, rfl⟩ := h b y hb
    have key : ∀ x y : ℝ, 0 ≤ x → x ≤ y → (y - x) ^ k ≤ y ^ k - x ^ k := fun x y x0 l => by
      have := pow_add_pow_le (sub_nonneg.mpr l) x0 k0
      rw [sub_add_cancel] at this; linarith
    rw [Real.dist_eq] at l ⊢
    rcases le_total x y with m | m
    · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr m)]
      rw [abs_sub_comm] at l
      exact lt_of_pow_lt_pow_left₀ k e.le ((key x y x0 m).trans_lt ((le_abs_self _).trans_lt l))
    · rw [abs_of_nonneg (sub_nonneg.mpr m)]
      exact lt_of_pow_lt_pow_left₀ k e.le ((key y x y0 m).trans_lt ((le_abs_self _).trans_lt l))⟩
theorem cbrt_near {x y ε : ℝ} (e : 0 < ε) (l : |x ^ 3 - y ^ 3| < ε ^ 3 / 4) : |x - y| < ε := by
  refine lt_of_pow_lt_pow_left₀ 3 e.le (lt_of_le_of_lt ?_ (show 4 * |x ^ 3 - y ^ 3| < ε ^ 3 by linarith))
  have : x ^ 3 - y ^ 3 = (x - y) * (x ^ 2 + x * y + y ^ 2) := by ring
  have q : 0 ≤ x ^ 2 + x * y + y ^ 2 := by nlinarith [sq_nonneg (x + y), sq_nonneg x, sq_nonneg y]
  rw [this, abs_mul, abs_of_nonneg q]
  have s : |x - y| ^ 2 = (x - y) ^ 2 := sq_abs _
  have a := abs_nonneg (x - y)
  nlinarith [mul_nonneg a (sq_nonneg (x + y))]
theorem cbrt_uniform : Unary.UniformlyContinuous Reals.cbrt := Metric.uniformContinuous_iff.mpr fun ε e =>
  ⟨ε ^ 3 / 4, by positivity, fun {a b} l => by
    rw [Real.dist_eq] at l ⊢
    refine cbrt_near e ?_
    rwa [Reals.cube_cbrt, Reals.cube_cbrt]⟩
theorem squeeze (n : ℕ) {k : ℕ} (h : 2 ≤ k) : n * ((1 : ℝ) / (n + 1)) ^ k < 1 / (n + 1) := by
  have a : (0 : ℝ) < 1 / (n + 1) := by positivity
  have b : (1 : ℝ) / (n + 1) ≤ 1 := by rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have c := pow_le_pow_of_le_one a.le b h
  have d : (n + 1 : ℝ) * (1 / (n + 1)) = 1 := by field_simp
  have n0 := (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
  have := mul_le_mul_of_nonneg_left c n0
  nlinarith
theorem root {k : ℕ} (h : 2 ≤ k) {g : ℝ → ℝ → Prop} (r : ∀ x, 0 ≤ x → g (x ^ k) x) : ¬ PartialUnary.Lipschitz g :=
  faster_part (fun n => (1 / (n + 1)) ^ k) (fun _ => 0) (fun n => 1 / (n + 1)) (fun _ => 0) (fun n => r _ (by positivity))
    (fun n => by simpa [show k ≠ 0 by omega] using r 0 le_rfl) fun n => by
    rw [Real.dist_eq, Real.dist_eq, sub_zero, sub_zero, abs_of_pos (by positivity), abs_of_pos (by positivity)]; exact squeeze n h
theorem cbrt : ¬ Unary.Lipschitz Reals.cbrt := faster (fun n => (1 / (n + 1)) ^ 3) (fun _ => 0) fun n => by
  rw [Reals.cbrt_eq rfl, Reals.cbrt_eq (show (0 : ℝ) ^ 3 = 0 by norm_num), Real.dist_eq, Real.dist_eq, sub_zero, sub_zero, abs_of_pos (by positivity), abs_of_pos (by positivity)]
  exact squeeze n (by norm_num)
theorem sqrt_power {a x : ℝ} (h : 0 ≤ a ∧ √a = x) : 0 ≤ x ∧ x ^ 2 = a := ⟨by rw [← h.2]; exact Real.sqrt_nonneg _, by rw [← h.2]; exact Real.sq_sqrt h.1⟩
theorem fourth_root_power {a x : ℝ} (h : 0 ≤ a ∧ √(√a) = x) : 0 ≤ x ∧ x ^ 4 = a := ⟨by rw [← h.2]; exact Real.sqrt_nonneg _, by
  rw [← h.2, show 4 = 2 * 2 by rfl, pow_mul, Real.sq_sqrt (Real.sqrt_nonneg _), Real.sq_sqrt h.1]⟩
theorem power_fourth_root (x : ℝ) (h : 0 ≤ x) : 0 ≤ x ^ 4 ∧ √(√(x ^ 4)) = x := ⟨by positivity, by
  rw [show x ^ 4 = (x ^ 2) ^ 2 by ring, Real.sqrt_sq (by positivity), Real.sqrt_sq h]⟩

/-! The inverses of the trigonometric functions: continuous on a compact part, but vertical at its ends. -/

theorem arccos_all : UniformContinuousOn Real.arccos (Set.Icc (-1) 1) := isCompact_Icc.uniformContinuousOn_of_continuous Real.continuous_arccos.continuousOn
theorem arcsin_all : UniformContinuousOn Real.arcsin (Set.Icc (-1) 1) := isCompact_Icc.uniformContinuousOn_of_continuous Real.continuous_arcsin.continuousOn
theorem arccos_uniform : PartialUnary.UniformlyContinuous fun a b : ℝ => (-1 ≤ a ∧ a ≤ 1) ∧ Real.arccos a = b :=
  ⟨Real.arccos, fun _ _ h => h.2, arccos_all.mono fun _ ⟨_, h, _⟩ => h⟩
theorem arcsin_uniform : PartialUnary.UniformlyContinuous fun a b : ℝ => (-1 ≤ a ∧ a ≤ 1) ∧ Real.arcsin a = b :=
  ⟨Real.arcsin, fun _ _ h => h.2, arcsin_all.mono fun _ ⟨_, h, _⟩ => h⟩
theorem inverse_near : UniformContinuousOn (fun a : ℝ => a⁻¹) {a | 1 ≤ |a|} :=
  (LipschitzOnWith.of_dist_le_mul (K := 1) fun a ha b hb => by
    have ha : 1 ≤ |a| := ha
    have hb : 1 ≤ |b| := hb
    have a0 : a ≠ 0 := abs_pos.mp (by linarith)
    have b0 : b ≠ 0 := abs_pos.mp (by linarith)
    have p : 1 ≤ |a| * |b| := by nlinarith
    rw [Real.dist_eq, Real.dist_eq, inv_sub_inv a0 b0, abs_div, abs_mul, abs_sub_comm b a, NNReal.coe_one, one_mul]
    exact div_le_self (abs_nonneg _) p).uniformContinuousOn
theorem inverse_maps : Set.MapsTo (fun a : ℝ => a⁻¹) {a | 1 ≤ |a|} (Set.Icc (-1) 1) := fun a h => by
  have : |a⁻¹| ≤ 1 := by rw [abs_inv]; exact inv_le_one_of_one_le₀ h
  exact abs_le.mp this
theorem arcsec_uniform : PartialUnary.UniformlyContinuous fun a b : ℝ => 1 ≤ |a| ∧ Real.arccos a⁻¹ = b :=
  ⟨fun a => Real.arccos a⁻¹, fun _ _ h => h.2, (arccos_all.comp inverse_near inverse_maps).mono fun _ ⟨_, h, _⟩ => h⟩
theorem arccsc_uniform : PartialUnary.UniformlyContinuous fun a b : ℝ => 1 ≤ |a| ∧ Real.arcsin a⁻¹ = b :=
  ⟨fun a => Real.arcsin a⁻¹, fun _ _ h => h.2, (arcsin_all.comp inverse_near inverse_maps).mono fun _ ⟨_, h, _⟩ => h⟩

/-- A small angle, and its cosine, which is much closer to 1. -/
theorem small (n : ℕ) : 0 < (1 : ℝ) / (n + 1) ∧ (1 : ℝ) / (n + 1) ≤ 1 ∧ 1 / 2 ≤ Real.cos (1 / (n + 1)) ∧
    2 * n * (1 - Real.cos (1 / (n + 1))) < 1 / (n + 1) := by
  have a : (0 : ℝ) < 1 / (n + 1) := by positivity
  have b : (1 : ℝ) / (n + 1) ≤ 1 := by rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have c := Real.one_sub_sq_div_two_le_cos (x := 1 / (n + 1))
  have s := squeeze n (le_refl 2)
  have n0 := (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
  refine ⟨a, b, by nlinarith, ?_⟩
  have := mul_le_mul_of_nonneg_left (show 1 - Real.cos (1 / (n + 1)) ≤ (1 / (n + 1) : ℝ) ^ 2 / 2 by linarith) n0
  linarith
private theorem back (n : ℕ) : Real.arccos (Real.cos (1 / (n + 1))) = 1 / (n + 1) :=
  Real.arccos_cos (small n).1.le ((small n).2.1.trans (by linarith [Real.pi_gt_three]))
theorem arccos : ¬ PartialUnary.Lipschitz fun a b : ℝ => (-1 ≤ a ∧ a ≤ 1) ∧ Real.arccos a = b :=
  faster_part (fun n => Real.cos (1 / (n + 1))) (fun _ => 1) (fun n => 1 / (n + 1)) (fun _ => 0)
    (fun n => ⟨⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩, back n⟩) (fun _ => ⟨by norm_num, Real.arccos_one⟩) fun n => by
    obtain ⟨a, _, _, s⟩ := small n
    have l := Real.cos_le_one (1 / (n + 1))
    have n0 := (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
    rw [dist_comm, Real.dist_eq, Real.dist_eq, sub_zero, abs_of_pos a, abs_of_nonneg (by linarith)]
    nlinarith [mul_nonneg n0 (sub_nonneg.mpr l)]
theorem arcsin : ¬ PartialUnary.Lipschitz fun a b : ℝ => (-1 ≤ a ∧ a ≤ 1) ∧ Real.arcsin a = b :=
  faster_part (fun n => Real.cos (1 / (n + 1))) (fun _ => 1) (fun n => Real.pi / 2 - 1 / (n + 1)) (fun _ => Real.pi / 2)
    (fun n => ⟨⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩, by rw [Real.arcsin_eq_pi_div_two_sub_arccos, back]⟩) (fun _ => ⟨by norm_num, Real.arcsin_one⟩) fun n => by
    obtain ⟨a, _, _, s⟩ := small n
    have l := Real.cos_le_one (1 / (n + 1))
    have n0 := (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
    rw [dist_comm, Real.dist_eq, Real.dist_eq, abs_of_nonneg (by linarith), show Real.pi / 2 - 1 / (n + 1) - Real.pi / 2 = -(1 / (n + 1)) by ring, abs_neg, abs_of_pos a]
    nlinarith [mul_nonneg n0 (sub_nonneg.mpr l)]
private theorem outside (n : ℕ) : 1 ≤ |(Real.cos (1 / (n + 1)))⁻¹| ∧ n * dist (Real.cos (1 / (n + 1)))⁻¹ 1 < 1 / (n + 1) := by
  obtain ⟨a, _, c, s⟩ := small n
  have l := Real.cos_le_one (1 / (n + 1))
  have n0 := (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
  have p : 0 < Real.cos (1 / (n + 1)) := by linarith
  have i := (one_le_inv₀ p).mpr l
  refine ⟨by rwa [abs_of_pos (inv_pos.mpr p)], lt_of_le_of_lt ?_ s⟩
  have t : (Real.cos (1 / (n + 1)))⁻¹ ≤ 2 := by rw [inv_le_comm₀ p two_pos]; linarith
  have e : (Real.cos (1 / (n + 1)))⁻¹ - 1 = (Real.cos (1 / (n + 1)))⁻¹ * (1 - Real.cos (1 / (n + 1))) := by field_simp
  rw [Real.dist_eq, abs_of_nonneg (by linarith), e, mul_comm (2 : ℝ), mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right t (by linarith)) n0
theorem arcsec : ¬ PartialUnary.Lipschitz fun a b : ℝ => 1 ≤ |a| ∧ Real.arccos a⁻¹ = b :=
  faster_part (fun n => (Real.cos (1 / (n + 1)))⁻¹) (fun _ => 1) (fun n => 1 / (n + 1)) (fun _ => 0)
    (fun n => ⟨(outside n).1, by rw [inv_inv, back]⟩) (fun _ => ⟨by norm_num, by rw [inv_one, Real.arccos_one]⟩) fun n => by
    rw [Real.dist_eq _ (0 : ℝ), sub_zero, abs_of_pos (small n).1]; exact (outside n).2
theorem arccsc : ¬ PartialUnary.Lipschitz fun a b : ℝ => 1 ≤ |a| ∧ Real.arcsin a⁻¹ = b :=
  faster_part (fun n => (Real.cos (1 / (n + 1)))⁻¹) (fun _ => 1) (fun n => Real.pi / 2 - 1 / (n + 1)) (fun _ => Real.pi / 2)
    (fun n => ⟨(outside n).1, by rw [inv_inv, Real.arcsin_eq_pi_div_two_sub_arccos, back]⟩) (fun _ => ⟨by norm_num, by rw [inv_one, Real.arcsin_one]⟩) fun n => by
    rw [Real.dist_eq _ (Real.pi / 2), show Real.pi / 2 - 1 / (n + 1) - Real.pi / 2 = -(1 / (n + 1)) by ring, abs_neg, abs_of_pos (small n).1]; exact (outside n).2

theorem arcosh_uniform : PartialUnary.UniformlyContinuous fun a b : ℝ => 1 ≤ a ∧ Real.arcosh a = b :=
  uniform_of fun ε e => ⟨ε ^ 2 / 2, by positivity, by
    have key : ∀ x y : ℝ, 0 ≤ x → x ≤ y → (y - x) ^ 2 / 2 ≤ Real.cosh y - Real.cosh x := fun x y x0 l => by
      have a : Real.cosh y = Real.cosh (y - x) * Real.cosh x + Real.sinh (y - x) * Real.sinh x := by rw [← Real.cosh_add, sub_add_cancel]
      have b := Real.one_le_cosh x
      have c := mul_nonneg (Real.sinh_nonneg_iff.mpr (sub_nonneg.mpr l)) (Real.sinh_nonneg_iff.mpr x0)
      have d : 1 + (y - x) ^ 2 / 2 ≤ Real.cosh (y - x) := by
        have s := Real.self_le_sinh_iff.mpr (show 0 ≤ (y - x) / 2 by linarith)
        have t := Real.cosh_two_mul ((y - x) / 2)
        have u := Real.cosh_sq ((y - x) / 2)
        rw [show 2 * ((y - x) / 2) = y - x by ring] at t
        nlinarith
      have f := Real.one_le_cosh (y - x)
      nlinarith
    rintro a b x y ⟨ha, rfl⟩ ⟨hb, rfl⟩ l
    have k : ∀ a b : ℝ, 1 ≤ a → a ≤ b → |a - b| < ε ^ 2 / 2 → Real.arcosh b - Real.arcosh a < ε := fun a b ha m l => by
      have hb := ha.trans m
      have n : Real.arcosh a ≤ Real.arcosh b := (Real.arcosh_le_arcosh (by linarith) (by linarith)).mpr m
      have := key _ _ (Real.arcosh_nonneg ha) n
      rw [Real.cosh_arcosh ha, Real.cosh_arcosh hb] at this
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr m)] at l
      exact lt_of_pow_lt_pow_left₀ 2 e.le (by linarith)
    rw [Real.dist_eq] at l ⊢
    rcases le_total a b with m | m
    · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr ((Real.arcosh_le_arcosh (by linarith) (by linarith)).mpr m))]; exact k a b ha m l
    · rw [abs_of_nonneg (sub_nonneg.mpr ((Real.arcosh_le_arcosh (by linarith) (by linarith)).mpr m))]; exact k b a hb m (by rwa [abs_sub_comm])⟩
theorem arcosh : ¬ PartialUnary.Lipschitz fun a b : ℝ => 1 ≤ a ∧ Real.arcosh a = b := fun h => by
  have b (n : ℕ) : (0 : ℝ) < 1 / (n + 1) := by positivity
  refine faster_part (fun n => Real.cosh (1 / (n + 1))) (fun _ => 1) (fun n => 1 / (n + 1)) (fun _ => 0)
    (fun n => ⟨Real.one_le_cosh _, Real.arcosh_cosh (b n).le⟩) (fun _ => ⟨le_rfl, Real.arcosh_zero⟩) (fun n => ?_) h
  have l := Real.one_le_cosh (1 / (n + 1))
  rw [Real.dist_eq, Real.dist_eq, sub_zero, abs_of_pos (b n), abs_of_nonneg (by linarith)]
  have t := Real.cosh_le_exp_half_sq (1 / (n + 1))
  have c : (1 : ℝ) / (n + 1) ≤ 1 := by rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  let u := (1 / (n + 1) : ℝ) ^ 2 / 2
  have u0 : 0 ≤ u := by positivity
  have u1 : u ≤ 1 / 2 := by have : (1 / (n + 1) : ℝ) ^ 2 ≤ 1 := pow_le_one₀ (b n).le c; show _ / 2 ≤ _; linarith
  have e : Real.exp u ≤ 1 + 2 * u := by
    have i := Real.add_one_le_exp (-u)
    have j : Real.exp u * Real.exp (-u) = 1 := by rw [← Real.exp_add]; simp
    have := Real.exp_pos u
    nlinarith [mul_le_mul_of_nonneg_left i this.le, mul_nonneg u0 (by linarith : 0 ≤ 1 / 2 - u)]
  have n0 := (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
  have s := squeeze n (le_refl 2)
  have : Real.cosh (1 / (n + 1)) - 1 ≤ (1 / (n + 1) : ℝ) ^ 2 := by
    have : 2 * u = (1 / (n + 1) : ℝ) ^ 2 := by show 2 * (_ / 2) = _; ring
    linarith [t.trans e]
  exact (mul_le_mul_of_nonneg_left this n0).trans_lt s

/-! Functions that grow faster and faster. -/

theorem square : ¬ Unary.UniformlyContinuous fun x : ℝ => x ^ 2 := quadratic 1 zero_le_one fun x _ => by rw [abs_of_nonneg (sq_nonneg x)]; linarith
theorem cube : ¬ Unary.UniformlyContinuous fun x : ℝ => x ^ 3 := quadratic 1 zero_le_one fun x h => by
  rw [abs_of_nonneg (by positivity)]; nlinarith [mul_nonneg h (sq_nonneg (x - 1)), sq_nonneg (x - 1), mul_nonneg (add_nonneg h zero_le_one) (sq_nonneg (x - 1))]
theorem fourth_power : ¬ Unary.UniformlyContinuous fun x : ℝ => x ^ 4 := quadratic 1 zero_le_one fun x h => by
  rw [abs_of_nonneg (by positivity)]; nlinarith [sq_nonneg (x ^ 2 - 1), sq_nonneg x]
theorem exp : ¬ Unary.UniformlyContinuous Real.exp := quadratic 2 zero_le_two fun x h => by
  rw [abs_of_pos (Real.exp_pos x)]; linarith [Real.quadratic_le_exp_of_nonneg h]
theorem exp2 : ¬ Unary.UniformlyContinuous fun x : ℝ => (2 : ℝ) ^ x := by
  have l := Real.log_pos one_lt_two
  refine quadratic (2 / Real.log 2 ^ 2) (by positivity) fun x h => ?_
  have q := Real.quadratic_le_exp_of_nonneg (show 0 ≤ Real.log 2 * x by positivity)
  show x ^ 2 ≤ _ * (|(2 : ℝ) ^ x| + 1)
  rw [Real.rpow_def_of_pos two_pos, abs_of_pos (Real.exp_pos _), div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  have : 0 ≤ Real.log 2 * x := by positivity
  nlinarith
theorem sinh : ¬ Unary.UniformlyContinuous Real.sinh := quadratic 4 (by norm_num) fun x h => by
  rw [abs_of_nonneg (Real.sinh_nonneg_iff.mpr h), Real.sinh_eq]
  have := Real.exp_le_one_iff.mpr (show -x ≤ 0 by linarith)
  linarith [Real.quadratic_le_exp_of_nonneg h]
theorem cosh : ¬ Unary.UniformlyContinuous Real.cosh := quadratic 4 (by norm_num) fun x h => by
  rw [abs_of_pos (Real.cosh_pos x), Real.cosh_eq]
  linarith [Real.quadratic_le_exp_of_nonneg h, Real.exp_pos (-x)]

/-! Functions that grow without end near some number. -/

private theorem far {f : ℝ → ℝ} {l : Filter ℝ} (h : Tendsto f l atTop) : Tendsto (fun a => dist (f a) 0) l atTop := by
  simp only [Real.dist_eq, sub_zero]; exact tendsto_abs_atTop_atTop.comp h
private theorem deep {f : ℝ → ℝ} {l : Filter ℝ} (h : Tendsto f l atBot) : Tendsto (fun a => dist (f a) 0) l atTop := by
  simp only [Real.dist_eq, sub_zero]; exact tendsto_abs_atBot_atTop.comp h
theorem ln : ¬ PartialUnary.UniformlyContinuous fun a b : ℝ => 0 < a ∧ Real.log a = b :=
  blows_up (𝓝[>] 0) 0 0 nhdsWithin_le_nhds self_mem_nhdsWithin (deep Real.tendsto_log_nhdsGT_zero)
theorem log {b : ℝ} (h : 1 < b) : ¬ PartialUnary.UniformlyContinuous fun a x : ℝ => 0 < a ∧ Real.logb b a = x :=
  blows_up (𝓝[>] 0) 0 0 nhdsWithin_le_nhds self_mem_nhdsWithin (deep (Real.tendsto_logb_nhdsGT_zero h))
theorem inv : ¬ PartialUnary.UniformlyContinuous fun a b : ℝ => a ≠ 0 ∧ a⁻¹ = b :=
  blows_up (𝓝[>] 0) 0 0 nhdsWithin_le_nhds (eventually_mem_nhdsWithin.mono fun _ h => ne_of_gt h) (far tendsto_inv_nhdsGT_zero)
private theorem low : ∀ᶠ a in 𝓝[<] (Real.pi / 2), 0 < Real.cos a :=
  Filter.mem_of_superset (Ioo_mem_nhdsLT (show 0 < Real.pi / 2 by linarith [Real.pi_pos])) fun a h => Real.cos_pos_of_mem_Ioo ⟨by linarith [h.1, Real.pi_pos], h.2⟩
private theorem high : ∀ᶠ a in 𝓝[>] (0 : ℝ), 0 < Real.sin a :=
  Filter.mem_of_superset (Ioo_mem_nhdsGT Real.pi_pos) fun a h => Real.sin_pos_of_mem_Ioo h
theorem tan : ¬ PartialUnary.UniformlyContinuous fun a b : ℝ => Real.cos a ≠ 0 ∧ Real.tan a = b :=
  blows_up (𝓝[<] (Real.pi / 2)) (Real.pi / 2) 0 nhdsWithin_le_nhds (low.mono fun _ h => h.ne') (far Real.tendsto_tan_pi_div_two)
theorem sec_up : Tendsto (fun a => (Real.cos a)⁻¹) (𝓝[<] (Real.pi / 2)) atTop :=
  tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.mpr ⟨by
    have := (Real.continuous_cos.tendsto (Real.pi / 2)).mono_left (nhdsWithin_le_nhds (s := Set.Iio (Real.pi / 2)))
    rwa [Real.cos_pi_div_two] at this, low⟩)
theorem csc_up : Tendsto (fun a => (Real.sin a)⁻¹) (𝓝[>] (0 : ℝ)) atTop :=
  tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.mpr ⟨by
    have := (Real.continuous_sin.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    rwa [Real.sin_zero] at this, high⟩)
theorem sec : ¬ PartialUnary.UniformlyContinuous fun a b : ℝ => Real.cos a ≠ 0 ∧ (Real.cos a)⁻¹ = b :=
  blows_up (𝓝[<] (Real.pi / 2)) (Real.pi / 2) 0 nhdsWithin_le_nhds (low.mono fun _ h => h.ne') (far sec_up)
theorem csc : ¬ PartialUnary.UniformlyContinuous fun a b : ℝ => Real.sin a ≠ 0 ∧ (Real.sin a)⁻¹ = b :=
  blows_up (𝓝[>] 0) 0 0 nhdsWithin_le_nhds (high.mono fun _ h => h.ne') (far csc_up)
theorem cot : ¬ PartialUnary.UniformlyContinuous fun a b : ℝ => Real.sin a ≠ 0 ∧ Real.cos a / Real.sin a = b := by
  refine blows_up (𝓝[>] 0) 0 0 nhdsWithin_le_nhds (high.mono fun _ h => h.ne') (far ?_)
  have c := (Real.continuous_cos.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  rw [Real.cos_zero] at c
  exact c.pos_mul_atTop one_pos csc_up
theorem gamma_up : Tendsto Real.Gamma (𝓝[>] 0) atTop := by
  have c : Tendsto (fun a : ℝ => Real.Gamma (a + 1)) (𝓝[>] 0) (𝓝 1) := by
    have : ContinuousAt (fun a : ℝ => Real.Gamma (a + 1)) 0 :=
      ContinuousAt.comp (g := Real.Gamma) (by
        rw [zero_add]; exact (Real.differentiableAt_Gamma fun m h => by have := (Nat.cast_nonneg m : (0 : ℝ) ≤ m); linarith).continuousAt) (by fun_prop)
    have := this.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    rwa [zero_add, Real.Gamma_one] at this
  refine (c.pos_mul_atTop one_pos tendsto_inv_nhdsGT_zero).congr' (eventually_mem_nhdsWithin.mono fun a h => ?_)
  have h : 0 < a := h
  rw [Real.Gamma_add_one h.ne']; field_simp
theorem gamma : ¬ PartialUnary.UniformlyContinuous fun a b : ℝ => Real.Gamma a ≠ 0 ∧ Real.Gamma a = b :=
  blows_up (𝓝[>] 0) 0 0 nhdsWithin_le_nhds (eventually_mem_nhdsWithin.mono fun _ h => (Real.Gamma_pos_of_pos h).ne') (far gamma_up)
theorem artanh : ¬ PartialUnary.UniformlyContinuous fun a b : ℝ => (-1 < a ∧ a < 1) ∧ Real.artanh a = b := by
  refine apart_part 1 1 one_pos (fun n => Real.tanh (n + 1)) (fun n => Real.tanh n) (fun n => n + 1) (fun n => n)
    (fun n => ⟨⟨Real.neg_one_lt_tanh _, Real.tanh_lt_one _⟩, Real.artanh_tanh _⟩) (fun n => ⟨⟨Real.neg_one_lt_tanh _, Real.tanh_lt_one _⟩, Real.artanh_tanh _⟩)
    (fun n => ?_) fun n => by rw [Real.dist_eq]; norm_num
  have m : Real.tanh n ≤ Real.tanh (n + 1) := by
    have s := Real.sinh_sub ((n : ℝ) + 1) n
    rw [show (n : ℝ) + 1 - n = 1 by ring] at s
    have := Real.sinh_pos_iff.mpr one_pos
    rw [Real.tanh_eq_sinh_div_cosh, Real.tanh_eq_sinh_div_cosh, div_le_div_iff₀ (Real.cosh_pos _) (Real.cosh_pos _)]; linarith
  have n0 := (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
  rw [Real.dist_eq, abs_of_nonneg (by linarith)]
  have a := Real.tanh_lt_one (n + 1)
  have b : 1 - Real.tanh n ≤ 1 / (n + 1) := by
    have c := Real.cosh_pos (n : ℝ)
    rw [Real.tanh_eq_sinh_div_cosh, show 1 - Real.sinh n / Real.cosh n = (Real.cosh n - Real.sinh n) / Real.cosh n by field_simp, Real.cosh_sub_sinh,
      div_le_div_iff₀ c (by positivity), Real.cosh_eq]
    have e := Real.add_one_le_exp (2 * (n : ℝ))
    have i : Real.exp n = Real.exp (-n) * Real.exp (2 * n) := by rw [← Real.exp_add]; congr 1; ring
    have p := Real.exp_pos (-(n : ℝ))
    rw [i]; nlinarith [mul_le_mul_of_nonneg_left e p.le]
  linarith

end Odbas.Slopes
