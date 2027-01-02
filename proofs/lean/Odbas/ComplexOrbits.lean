import Odbas.ComplexLogarithms
import Odbas.RealOrbits
import Odbas.SymmetricInterval

/-! Which functions on ℂ are eventually periodic, and some more real ones. -/

namespace Odbas.Orbits
open Domains

/-! ### Real orbits that always go the same way -/

theorem powers {K : Type*} [Ring K] [LinearOrder K] [IsStrictOrderedRing K] {n : ℕ} (n2 : 2 ≤ n) : ¬ Unary.EventuallyPeriodic fun a : K => a ^ n :=
  rising (fun x => 1 < x) id (a := 2) one_lt_two fun x h => ⟨one_lt_pow₀ h (by omega), lt_self_pow₀ h (by omega)⟩
theorem real_exp : ¬ Unary.EventuallyPeriodic Real.exp :=
  rising (fun _ => True) id (a := 0) trivial fun x _ => ⟨trivial, by show x < Real.exp x; linarith [Real.add_one_le_exp x]⟩
theorem real_exp2 : ¬ Unary.EventuallyPeriodic fun x : ℝ => (2 : ℝ) ^ x :=
  rising (fun x => 0 ≤ x) id (a := 0) le_rfl fun x h => ⟨by positivity, by
    show x < 2 ^ x
    rw [Real.rpow_def_of_pos two_pos]
    have := Real.quadratic_le_exp_of_nonneg (x := Real.log 2 * x) (mul_nonneg (Real.log_nonneg one_le_two) h)
    have l := log_two_range.1
    have : 0.69 * x ≤ Real.log 2 * x := mul_le_mul_of_nonneg_right l.le h
    nlinarith [sq_nonneg (x - 1.3)]⟩
theorem real_sin : ¬ Unary.EventuallyPeriodic Real.sin :=
  rising (fun x => 0 < x ∧ x ≤ 1) (fun x => -x) (a := 1) ⟨one_pos, le_rfl⟩ fun x ⟨h, k⟩ =>
    ⟨⟨Real.sin_pos_of_pos_of_lt_pi h (by linarith [Real.pi_gt_three]), Real.sin_le_one x⟩, neg_lt_neg (Real.sin_lt h)⟩
/-- From 0, one never comes back to 0. -/
theorem real_cos : ¬ Unary.EventuallyPeriodic Real.cos := by
  have pos {x : ℝ} (h : 0 ≤ x ∧ x ≤ 1) : 0 < Real.cos x := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three], by linarith [Real.pi_gt_three]⟩
  exact outside (fun x => 0 ≤ x ∧ x ≤ 1) (a := 0) ⟨le_rfl, zero_le_one⟩ (fun x h => ⟨(pos h).le, Real.cos_le_one x⟩)
    (fun x y h k => Real.injOn_cos ⟨h.1, by linarith [Real.pi_gt_three]⟩ ⟨k.1, by linarith [Real.pi_gt_three]⟩) fun x h => (pos h).ne'
theorem real_sinh : ¬ Unary.EventuallyPeriodic Real.sinh :=
  rising (fun x => 0 < x) id (a := 1) one_pos fun _ h => ⟨Real.sinh_pos_iff.mpr h, Real.self_lt_sinh_iff.mpr h⟩
theorem real_cosh : ¬ Unary.EventuallyPeriodic Real.cosh :=
  rising (fun _ => True) id (a := 0) trivial fun x _ => ⟨trivial, Hyperbolic.self_lt_cosh x⟩
theorem real_arccot : ¬ Unary.EventuallyPeriodic Reals.arccot :=
  outside (fun _ => True) (a := 0) trivial (fun _ _ => trivial) (fun _ _ _ _ h => FixedPoints.arccot_strictAnti.injective h) fun x _ h => by
    have := Real.arctan_lt_pi_div_two x; unfold Reals.arccot at h; linarith

/-- The denominators, when simplified, are 3, 3², 3⁴, 3⁸… -/
theorem double_angle : ¬ Unary.EventuallyPeriodic SymmetricInterval.double := by
  open SymmetricInterval in
  have key (m n : ℕ) (l : m < n) : Unary.power double third m ≠ Unary.power double third n := fun h => by
    obtain ⟨p, hp, k⟩ := double_third n
    obtain ⟨q, _, j⟩ := double_third m
    rw [← h] at k
    have e : 2 ^ m < 2 ^ n := Nat.pow_lt_pow_right (by norm_num) l
    refine hp ⟨q * 3 ^ (2 ^ n - 2 ^ m - 1), ?_⟩
    have : (p : ℝ) = 3 * (q * 3 ^ (2 ^ n - 2 ^ m - 1)) := by
      rw [← k, ← j, show 2 ^ n = 2 ^ m + (2 ^ n - 2 ^ m - 1) + 1 by omega, show 2 ^ m + (2 ^ n - 2 ^ m - 1) + 1 - 2 ^ m - 1 = 2 ^ n - 2 ^ m - 1 by omega,
        pow_add, pow_add]; ring
    exact_mod_cast this
  exact total (fun n => Unary.power SymmetricInterval.double SymmetricInterval.third n) (fun _ => rfl) fun m n h => by
    rcases lt_trichotomy m n with l | l | l
    exacts [absurd h (key _ _ l), l, absurd h.symm (key _ _ l)]

/-- 1/x is undone by itself. -/
theorem inverse {K : Type*} [DivisionRing K] : PartialUnary.EventuallyPeriodic (fun a b : K => a ≠ 0 ∧ a⁻¹ = b) := fun a => by
  have w := wellDefined (D := fun a : K => a ≠ 0) (g := fun a => a⁻¹)
  by_cases h : a = 0
  · obtain ⟨m, k⟩ := ends_none (f := fun a b : K => a ≠ 0 ∧ a⁻¹ = b) (a := a) fun x k => k.1 h
    exact ⟨m, 0, k⟩
  · refine ⟨0, 1, fun v => ?_⟩
    rw [power_succ w (show a ≠ 0 ∧ a⁻¹ = a⁻¹ from ⟨h, rfl⟩) 1, power_succ w (show a⁻¹ ≠ 0 ∧ (a⁻¹)⁻¹ = a from ⟨inv_ne_zero h, inv_inv a⟩) 0]
/-- 4, 3! = 6, 5! = 120… -/
theorem gamma {S : Type*} {f : S → S → Prop} (w : PartialUnary.WellDefined f) (i : ℕ → S) (inj : Function.Injective i)
    (h : ∀ n, 4 ≤ n → f (i n) (i (n - 1).factorial)) : ¬ PartialUnary.EventuallyPeriodic f := by
  obtain ⟨x, _, k⟩ := orbit (f := fun m n => 4 ≤ m ∧ n = (m - 1).factorial ∧ m < n) (fun n => 4 ≤ n) le_rfl fun n h =>
    ⟨(n - 1).factorial, ⟨h, rfl, factorial_up h⟩, h.trans (factorial_up h).le⟩
  have m : StrictMono x := strictMono_nat_of_lt_succ fun n => (k n).2.2.2
  exact «partial» w (fun n => i (x n)) (fun n => by have := h (x n) (k n).1; rwa [← (k n).2.2.1] at this) fun a b e => m.injective (inj e)

/-! ### Complex numbers -/

theorem of_real {f : ℂ → ℂ} {g : ℝ → ℝ} (h : ∀ r : ℝ, f r = g r) : ¬ Unary.EventuallyPeriodic g → ¬ Unary.EventuallyPeriodic f :=
  part (fun r : ℝ => (r : ℂ)) Complex.ofReal_injective h
theorem complex_roots {n : ℕ} (n2 : 2 ≤ n) : ¬ Unary.EventuallyPeriodic fun a : ℂ => a ^ (1 / n : ℂ) := by
  obtain ⟨x, h, inj⟩ := root_down n2
  exact total (fun k => (x k : ℂ)) (fun k => by
    have := ComplexRoots.root_real (n := n) (by omega) (show 0 ≤ x (k + 1) by linarith [(h (k + 1)).1])
    rw [← (h k).2] at this; exact this) fun _ _ e => inj (Complex.ofReal_injective e)

open ComplexLogarithms in
/-- A number that is not real has a logarithm that is not real, and never gets to 0. From 5i, one never comes
back, because the logarithms have a smaller imaginary part. -/
theorem log_orbit {k b : ℂ} (r : Base k b) : ∃ x : ℕ → ℂ, (∀ n, (x n).im ≠ 0 ∧ L k (x n) (x (n + 1))) ∧ Function.Injective x := by
  obtain ⟨c, rfl, c1, c2⟩ := r.real
  have im (z : ℂ) : (Complex.log z / c).im = z.arg / c := by rw [Complex.div_ofReal_im, Complex.log_im]
  obtain ⟨x, e, h⟩ := orbit (f := L c) (fun z => z.im ≠ 0) (a := 5 * Complex.I) (by simp) fun z hz =>
    ⟨_, ⟨fun h => hz (by rw [h, Complex.zero_im]), rfl⟩, by
      rw [im]; exact div_ne_zero (fun a => hz (Complex.arg_eq_zero_iff.mp a).2) (by linarith)⟩
  refine ⟨x, h, never_back (f := L c) x (fun n => (h n).2) (fun n m y => injective r _ _ _) fun n ⟨_, k⟩ => ?_⟩
  have := congrArg Complex.im k
  rw [im, e, div_eq_iff (by linarith)] at this
  simp at this
  have := Complex.arg_le_pi (x n); linarith [Real.pi_lt_d2]
theorem logs {k b : ℂ} (r : ComplexLogarithms.Base k b) : ¬ PartialUnary.EventuallyPeriodic (ComplexLogarithms.L k) := by
  obtain ⟨x, h, inj⟩ := log_orbit r
  exact «partial» (wellDefined (D := fun a : ℂ => a ≠ 0) (g := fun a => Complex.log a / k)) x (fun n => (h n).2) inj

end Odbas.Orbits
