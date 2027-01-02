import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Arcosh
import Mathlib.Analysis.Complex.ExponentialBounds
import Odbas.Dirichlet
import Odbas.FarAway
import Odbas.Flat
import Odbas.Hyperbolic
import Odbas.Reals
import Odbas.Slopes
import Odbas.Thomae
import Odbas.Weierstrass
import Odbas.Cantor

/-! Where the functions of ℝ go, far away and near the numbers where they are not defined. -/

namespace Odbas.FarAway
open Filter Topology PartialUnary

/-! ### How fast they grow -/

theorem exp_big (n : ℕ) : (n : ℝ) * (2 * n) ≤ Real.exp (2 * n) := by
  have := Real.quadratic_le_exp_of_nonneg (show (0 : ℝ) ≤ 2 * n by positivity)
  nlinarith [n.cast_nonneg (α := ℝ)]
theorem sinh_big (n : ℕ) : (n : ℝ) * (4 * n) ≤ Real.sinh (4 * n) := by
  have a := Real.quadratic_le_exp_of_nonneg (show (0 : ℝ) ≤ 4 * n by positivity)
  have b := Real.exp_le_one_iff.mpr (show -(4 * n : ℝ) ≤ 0 by linarith [n.cast_nonneg (α := ℝ)])
  rw [Real.sinh_eq]; nlinarith [n.cast_nonneg (α := ℝ)]
theorem cosh_big (n : ℕ) : (n : ℝ) * (4 * n) ≤ Real.cosh (4 * n) := (sinh_big n).trans (Real.sinh_lt_cosh _).le
theorem four (n : ℕ) : (n : ℝ) ≤ 4 * n := by linarith [n.cast_nonneg (α := ℝ)]
theorem twice (n : ℕ) : (n : ℝ) ≤ 2 * n := by linarith [n.cast_nonneg (α := ℝ)]
theorem exp_up (n : ℕ) : (n : ℝ) ≤ Real.exp (2 * n) := (twice n).trans (by linarith [Real.add_one_le_exp (2 * n : ℝ)])
theorem sinh_up (n : ℕ) : (n : ℝ) ≤ Real.sinh (4 * n) := (four n).trans (Real.self_le_sinh_iff.mpr (by positivity))
theorem cosh_up (n : ℕ) : (n : ℝ) ≤ Real.cosh (4 * n) := (sinh_up n).trans (Real.sinh_lt_cosh _).le
theorem rpow_big {b : ℕ} (h : 2 ≤ b) (n : ℕ) : (n : ℝ) * (2 * n) ≤ (b : ℝ) ^ (2 * n : ℝ) := by
  rw [show (2 * n : ℝ) = (2 * n : ℕ) by push_cast; rfl, Real.rpow_natCast]
  exact_mod_cast (exp2_big n).trans (Nat.pow_le_pow_left h _)
theorem rpow_up {b : ℕ} (h : 2 ≤ b) (n : ℕ) : (n : ℝ) ≤ (b : ℝ) ^ (2 * n : ℝ) := by
  rw [show (2 * n : ℝ) = (2 * n : ℕ) by push_cast; rfl, Real.rpow_natCast]
  exact_mod_cast (Nat.le_mul_of_pos_left n two_pos).trans (Nat.lt_pow_self h).le

section
variable {g : ℝ → ℝ → Prop} (u x : ℕ → ℝ)
/-- These lemmas are about a series of numbers and their results, neither of them negative. -/
theorem flees_up (t : ∀ n : ℕ, (n : ℝ) ≤ u n) (d : ∀ n, g (u n) (x n)) (h : ∀ n : ℕ, (n : ℝ) ≤ x n) : NoLimit g atTop :=
  flees_on self u x (up t) d fun n => (h n).trans (le_abs_self _)
theorem flees_down (t : ∀ n : ℕ, u n ≤ -(n : ℝ)) (d : ∀ n, g (u n) (x n)) (h : ∀ n : ℕ, (n : ℝ) ≤ |x n|) : NoLimit g atBot :=
  flees_on self u x (down t) d h
theorem fast_up (t : ∀ n : ℕ, (n : ℝ) ≤ u n) (d : ∀ n, g (u n) (x n)) (h : ∀ n : ℕ, n * u n ≤ x n) : NoSlant g atTop :=
  fast_on self real_top u x (up t) d fun n => by
    rw [Real.norm_of_nonneg (n.cast_nonneg.trans (t n))]; exact (h n).trans (le_abs_self _)
theorem fast_down (t : ∀ n : ℕ, u n ≤ -(n : ℝ)) (d : ∀ n, g (u n) (x n)) (h : ∀ n : ℕ, n * |u n| ≤ |x n|) : NoSlant g atBot :=
  fast_on self real_bot u x (down t) d h
theorem slow_up (t : ∀ n : ℕ, (n : ℝ) ≤ u n) (d : ∀ n, g (u n) (x n)) (h : ∀ n : ℕ, n * |x n| ≤ u n) : NoSlant g atTop :=
  slow_on self real_top u x (up t) d fun n => (h n).trans (le_abs_self _)
theorem slow_down (t : ∀ n : ℕ, u n ≤ -(n : ℝ)) (d : ∀ n, g (u n) (x n)) (h : ∀ n : ℕ, n * |x n| ≤ |u n|) : NoSlant g atBot :=
  slow_on self real_bot u x (down t) d h
theorem bounded_real (C : ℝ) (h : ∀ a x, g a x → |x| ≤ C) : ¬ ObliquelyAsymptotic g :=
  not_oblique_real (bounded_slant self real_top C h) (bounded_slant self real_bot C h)
theorem bounded_real_v (C : ℝ) (h : ∀ a x, g a x → |x| ≤ C) : ¬ VerticallyAsymptotic g :=
  bounded_part 0 C fun a x k => by rw [Real.dist_eq, sub_zero]; exact h a x k
/-- Nothing below some number, nor above some other one. -/
theorem none_h (m n : ℝ) (h : ∀ a x, g a x → m ≤ a ∧ a ≤ n) : ¬ HorizontallyAsymptotic g := not_horizontal_real
  (nothing ((eventually_gt_atTop n).mono fun a k x e => (h a x e).2.not_gt k)) (nothing ((eventually_lt_atBot m).mono fun a k x e => (h a x e).1.not_gt k))
theorem none_o (m n : ℝ) (h : ∀ a x, g a x → m ≤ a ∧ a ≤ n) : ¬ ObliquelyAsymptotic g := not_oblique_real
  (nothing_slant ((eventually_gt_atTop n).mono fun a k x e => (h a x e).2.not_gt k)) (nothing_slant ((eventually_lt_atBot m).mono fun a k x e => (h a x e).1.not_gt k))
theorem below (m : ℝ) (h : ∀ a x, g a x → m ≤ a) : NoLimit g atBot := nothing ((eventually_lt_atBot m).mono fun a k x e => (h a x e).not_gt k)
theorem below_slant (m : ℝ) (h : ∀ a x, g a x → m ≤ a) : NoSlant g atBot := nothing_slant ((eventually_lt_atBot m).mono fun a k x e => (h a x e).not_gt k)
end

theorem horizontal {f : ℝ → ℝ} {y : ℝ} (h : Tendsto f atTop (𝓝 y)) : Unary.HorizontallyAsymptotic f := ⟨y, _, Set.mem_insert _ _, h⟩
theorem horizontal_left {f : ℝ → ℝ} {y : ℝ} (h : Tendsto f atBot (𝓝 y)) : Unary.HorizontallyAsymptotic f := ⟨y, _, Set.mem_insert_of_mem _ rfl, h⟩
/-- What grows without going above some number. -/
theorem levels_off {f : ℝ → ℝ} (m : Monotone f) (C : ℝ) (h : ∀ a, f a ≤ C) : Unary.HorizontallyAsymptotic f :=
  horizontal (tendsto_atTop_ciSup m ⟨C, by rintro _ ⟨a, rfl⟩; exact h a⟩)
theorem right_of {D : ℝ → Prop} {f : ℝ → ℝ} (a : ℝ) {m : Filter ℝ} (hm : m ∈ (Directions.far : Set (Filter ℝ))) (d : ∀ᶠ b in 𝓝[>] a, D b) (t : Tendsto f (𝓝[>] a) m) :
    VerticallyAsymptotic fun a b => D a ∧ f a = b := ⟨a, _, Set.mem_insert_of_mem _ rfl, m, hm, tends_part d t⟩
theorem left_of {D : ℝ → Prop} {f : ℝ → ℝ} (a : ℝ) {m : Filter ℝ} (hm : m ∈ (Directions.far : Set (Filter ℝ))) (d : ∀ᶠ b in 𝓝[<] a, D b) (t : Tendsto f (𝓝[<] a) m) :
    VerticallyAsymptotic fun a b => D a ∧ f a = b := ⟨a, _, Set.mem_insert _ _, m, hm, tends_part d t⟩
theorem far_top : atTop ∈ (Directions.far : Set (Filter ℝ)) := Set.mem_insert _ _
theorem far_bot : atBot ∈ (Directions.far : Set (Filter ℝ)) := Set.mem_insert_of_mem _ rfl
theorem after {a : ℝ} : ∀ᶠ b in 𝓝[>] a, a < b := eventually_mem_nhdsWithin

theorem dirichlet_turn (x : ℝ) : dirichlet (x + 1) = dirichlet x := by
  by_cases h : ∃ q : ℚ, (q : ℝ) = x
  · obtain ⟨q, rfl⟩ := h; rw [show (q : ℝ) + 1 = (q + 1 : ℚ) by push_cast; rfl, dirichlet_rat, dirichlet_rat]
  · rw [dirichlet_irrational h, dirichlet_irrational (by exact_mod_cast Irrational.add_natCast h 1)]
theorem thomae_range (x : ℝ) : dist (thomae x) 0 ≤ 1 := by
  rw [Real.dist_eq, sub_zero]
  by_cases h : Irrational x
  · rw [Thomae.irrational h]; norm_num
  · obtain ⟨q, rfl⟩ := not_not.mp h
    have : (1 : ℝ) ≤ q.den := by exact_mod_cast q.den_pos
    rw [Thomae.rat, abs_of_nonneg (by positivity), div_le_one (by positivity)]; exact this

/-! ### Trigonometry -/

theorem cos_low : ∀ᶠ a in 𝓝[<] (Real.pi / 2), Real.cos a ≠ 0 :=
  mem_of_superset (Ioo_mem_nhdsLT (show 0 < Real.pi / 2 by linarith [Real.pi_pos])) fun a h => (Real.cos_pos_of_mem_Ioo ⟨by linarith [h.1, Real.pi_pos], h.2⟩).ne'
theorem sin_high : ∀ᶠ a in 𝓝[>] (0 : ℝ), Real.sin a ≠ 0 :=
  mem_of_superset (Ioo_mem_nhdsGT Real.pi_pos) fun a h => (Real.sin_pos_of_mem_Ioo h).ne'
theorem cot_up : Tendsto (fun a => Real.cos a / Real.sin a) (𝓝[>] (0 : ℝ)) atTop := by
  have c := (Real.continuous_cos.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  rw [Real.cos_zero] at c
  exact c.pos_mul_atTop one_pos Slopes.csc_up
theorem artanh_up : Tendsto Real.artanh (𝓝[<] (1 : ℝ)) atTop := by
  refine tendsto_atTop.mpr fun C => ?_
  refine mem_of_superset (Ioo_mem_nhdsLT (Real.tanh_lt_one C)) fun a h => ?_
  show C ≤ Real.artanh a
  by_contra k
  have l : -1 < a := (Real.neg_one_lt_tanh C).trans h.1
  have := Hyperbolic.tanh_strictMono (not_le.mp k)
  rw [Real.tanh_artanh ⟨l, h.2⟩] at this
  exact (this.trans h.1).false
theorem flat_settles : Tendsto flat atTop (𝓝 1) := by
  have : Tendsto (fun x : ℝ => Real.exp (-1 / x ^ 2)) atTop (𝓝 (Real.exp 0)) :=
    (Real.continuous_exp.tendsto 0).comp (tendsto_const_nhds.div_atTop (tendsto_pow_atTop two_ne_zero))
  rw [Real.exp_zero] at this
  exact this.congr' ((eventually_gt_atTop 0).mono fun x h => (Flat.ne h.ne').symm)

/-! ### Γ below 0: between two whole numbers, it goes as high or as low as one wants -/

theorem gamma_between (k : ℕ) : ∀ C : ℝ, 0 ≤ C → ∃ a : ℝ, -k < a ∧ a < -k + 1 ∧ C ≤ |Real.Gamma a| := by
  induction k with
  | zero =>
    intro C _
    obtain ⟨a, h, l, r⟩ := ((Slopes.gamma_up.eventually_ge_atTop C).and (Ioo_mem_nhdsGT one_pos)).exists
    exact ⟨a, by simpa using l, by simpa using r, h.trans (le_abs_self _)⟩
  | succ k ih =>
    intro C c0
    have k0 := k.cast_nonneg (α := ℝ)
    obtain ⟨a, l, r, h⟩ := ih (C * (k + 1)) (by positivity)
    refine ⟨a - 1, by push_cast; linarith, by push_cast; linarith, ?_⟩
    have n : a - 1 ≠ 0 := by linarith
    have e := Real.Gamma_add_one n
    rw [sub_add_cancel] at e
    rw [e, abs_mul] at h
    have : |a - 1| ≤ k + 1 := abs_le.mpr ⟨by linarith, by linarith⟩
    have g0 := abs_nonneg (Real.Gamma (a - 1))
    have := h.trans (mul_le_mul_of_nonneg_right this g0)
    rw [mul_comm] at this
    exact le_of_mul_le_mul_left this (by positivity)
theorem gamma_down (n : ℕ) : ∃ a : ℝ, a ≤ -n ∧ Real.Gamma a ≠ 0 ∧ n ≤ |Real.Gamma a| ∧ n * |a| ≤ |Real.Gamma a| := by
  have n0 := n.cast_nonneg (α := ℝ)
  obtain ⟨a, l, r, h⟩ := gamma_between (n + 1) ((n + 1) * (n + 1)) (by positivity)
  push_cast at l r
  refine ⟨a, by linarith, fun e => ?_, by nlinarith, ?_⟩
  · rw [e, abs_zero] at h; nlinarith
  · have : |a| ≤ n + 1 := abs_le.mpr ⟨by linarith, by linarith⟩
    nlinarith [mul_le_mul_of_nonneg_left this n0]

end Odbas.FarAway
