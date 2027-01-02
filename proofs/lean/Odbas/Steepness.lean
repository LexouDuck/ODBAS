import Mathlib.Topology.Instances.Real.Lemmas
import Odbas.Analysis

/-! How much the results move when the number moves. -/

namespace Odbas.Steepness
variable {S : Type*} [PseudoMetricSpace S] {f : S → S} {g : S → S → Prop}

theorem not_isometry (a b : S) (h : dist (f a) (f b) ≠ dist a b) : ¬ Unary.Isometry f := fun i => h (i.dist_eq a b)
theorem not_isometry_part {a b x y : S} (h : g a x) (k : g b y) (n : dist x y ≠ dist a b) : ¬ PartialUnary.Isometry g := fun i =>
  n (by rw [dist_edist, dist_edist, i a b x y h k])
theorem isometry (h : ∀ a b, dist (f a) (f b) = dist a b) : Unary.Isometry f := Isometry.of_dist_eq h

/-! Lipschitz: the results are never more than `K` times further from each other. -/

theorem lipschitz (K : ℝ) (k0 : 0 ≤ K) (h : ∀ a b, dist (f a) (f b) ≤ K * dist a b) : Unary.Lipschitz f :=
  ⟨⟨K, k0⟩, LipschitzWith.of_dist_le_mul h⟩
theorem not_lipschitz (h : ∀ K : ℝ, 0 ≤ K → ∃ a b, K * dist a b < dist (f a) (f b)) : ¬ Unary.Lipschitz f := fun ⟨K, l⟩ => by
  obtain ⟨a, b, k⟩ := h K K.2; exact absurd (l.dist_le_mul a b) (not_le.mpr k)
theorem lipschitz_part {D : S → Prop} {f : S → S} (e : ∀ a x, g a x → D a ∧ f a = x) (K : ℝ) (k0 : 0 ≤ K)
    (h : ∀ a b, D a → D b → dist (f a) (f b) ≤ K * dist a b) : PartialUnary.Lipschitz g :=
  ⟨f, ⟨K, k0⟩, fun a x k => (e a x k).2, LipschitzOnWith.of_dist_le_mul fun a ⟨x, ha⟩ b ⟨y, hb⟩ => h a b (e a x ha).1 (e b y hb).1⟩
theorem not_lipschitz_part (h : ∀ K : ℝ, 0 ≤ K → ∃ a b x y, g a x ∧ g b y ∧ K * dist a b < dist x y) : ¬ PartialUnary.Lipschitz g :=
  fun ⟨f, K, e, l⟩ => by
    obtain ⟨a, b, x, y, ha, hb, k⟩ := h K K.2
    have := l.dist_le_mul a ⟨x, ha⟩ b ⟨y, hb⟩
    rw [e a x ha, e b y hb] at this; exact absurd this (not_le.mpr k)

/-! Uniformly continuous: how close two numbers have to be does not depend on where they are. -/

theorem not_uniform (ε : ℝ) (e : 0 < ε) (h : ∀ δ : ℝ, 0 < δ → ∃ a b, dist a b < δ ∧ ε ≤ dist (f a) (f b)) : ¬ Unary.UniformlyContinuous f := fun u => by
  obtain ⟨δ, d, l⟩ := Metric.uniformContinuous_iff.mp u ε e
  obtain ⟨a, b, k, m⟩ := h δ d; exact absurd (l k) (not_lt.mpr m)
theorem not_uniform_part (ε : ℝ) (e : 0 < ε) (h : ∀ δ : ℝ, 0 < δ → ∃ a b x y, g a x ∧ g b y ∧ dist a b < δ ∧ ε ≤ dist x y) :
    ¬ PartialUnary.UniformlyContinuous g := fun ⟨f, i, u⟩ => by
  obtain ⟨δ, d, l⟩ := Metric.uniformContinuousOn_iff.mp u ε e
  obtain ⟨a, b, x, y, ha, hb, k, m⟩ := h δ d
  have := l a ⟨x, ha⟩ b ⟨y, hb⟩ k
  rw [i a x ha, i b y hb] at this; exact absurd this (not_lt.mpr m)
/-- What does not move faster than some speed is uniformly continuous too. -/
theorem uniform_part (h : PartialUnary.Lipschitz g) : PartialUnary.UniformlyContinuous g := by
  obtain ⟨f, K, e, l⟩ := h; exact ⟨f, e, l.uniformContinuousOn⟩

/-- To be Lipschitz, it is enough to compare the results with each other. -/
theorem lipschitz_of {M : Type*} [MetricSpace M] [Inhabited M] {g : M → M → Prop} (K : ℝ) (k0 : 0 ≤ K)
    (h : ∀ a b x y, g a x → g b y → dist x y ≤ K * dist a b) : PartialUnary.Lipschitz g := by
  classical
  have only : ∀ a x y, g a x → g a y → y = x := fun a x y k l =>
    dist_le_zero.mp (by have := h a a y x l k; rwa [dist_self, mul_zero] at this)
  let f a := if k : ∃ x, g a x then k.choose else default
  have e : ∀ a x, g a x → f a = x := fun a x k => by
    have i : ∃ x, g a x := ⟨x, k⟩
    show (if k : ∃ x, g a x then k.choose else default) = x
    rw [dif_pos i]; exact only a x _ k i.choose_spec
  exact ⟨f, ⟨K, k0⟩, e, LipschitzOnWith.of_dist_le_mul fun a ⟨x, ha⟩ b ⟨y, hb⟩ => by
    rw [e a x ha, e b y hb]; exact h a b x y ha hb⟩
/-- The same to be uniformly continuous. -/
theorem uniform_of {M : Type*} [MetricSpace M] [Inhabited M] {g : M → M → Prop}
    (h : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ a b x y, g a x → g b y → dist a b < δ → dist x y < ε) :
    PartialUnary.UniformlyContinuous g := by
  classical
  have only : ∀ a x y, g a x → g a y → y = x := fun a x y k l => by
    by_contra n
    obtain ⟨δ, d, i⟩ := h _ (dist_pos.mpr n)
    exact lt_irrefl _ (i a a y x l k (by rwa [dist_self]))
  let f a := if k : ∃ x, g a x then k.choose else default
  have e : ∀ a x, g a x → f a = x := fun a x k => by
    have i : ∃ x, g a x := ⟨x, k⟩
    show (if k : ∃ x, g a x then k.choose else default) = x
    rw [dif_pos i]; exact only a x _ k i.choose_spec
  refine ⟨f, e, Metric.uniformContinuousOn_iff.mpr fun ε p => ?_⟩
  obtain ⟨δ, d, i⟩ := h ε p
  exact ⟨δ, d, fun a ⟨x, ha⟩ b ⟨y, hb⟩ k => by rw [e a x ha, e b y hb]; exact i a b x y ha hb k⟩

/-! Two series of numbers that are close to each other, with results that are far from each other. -/

theorem faster (u v : ℕ → S) (h : ∀ n, n * dist (u n) (v n) < dist (f (u n)) (f (v n))) : ¬ Unary.Lipschitz f :=
  not_lipschitz fun K _ => by
    obtain ⟨n, k⟩ := exists_nat_ge K
    exact ⟨u n, v n, (mul_le_mul_of_nonneg_right k dist_nonneg).trans_lt (h n)⟩
theorem faster_part (u v x y : ℕ → S) (hu : ∀ n, g (u n) (x n)) (hv : ∀ n, g (v n) (y n))
    (h : ∀ n, n * dist (u n) (v n) < dist (x n) (y n)) : ¬ PartialUnary.Lipschitz g :=
  not_lipschitz_part fun K _ => by
    obtain ⟨n, k⟩ := exists_nat_ge K
    exact ⟨u n, v n, x n, y n, hu n, hv n, (mul_le_mul_of_nonneg_right k dist_nonneg).trans_lt (h n)⟩
private theorem soon {C δ : ℝ} (d : 0 < δ) : ∃ n : ℕ, C / (n + 1) < δ := by
  obtain ⟨n, k⟩ := exists_nat_gt (C / δ)
  have n0 : (0 : ℝ) < n + 1 := by positivity
  exact ⟨n, by rw [div_lt_iff₀ n0]; rw [div_lt_iff₀ d] at k; nlinarith⟩
theorem apart (C ε : ℝ) (e : 0 < ε) (u v : ℕ → S) (k : ∀ n : ℕ, dist (u n) (v n) ≤ C / (n + 1))
    (h : ∀ n, ε ≤ dist (f (u n)) (f (v n))) : ¬ Unary.UniformlyContinuous f :=
  not_uniform ε e fun δ d => by
    obtain ⟨n, l⟩ := soon (C := C) d
    exact ⟨u n, v n, (k n).trans_lt l, h n⟩
theorem apart_part (C ε : ℝ) (e : 0 < ε) (u v x y : ℕ → S) (hu : ∀ n, g (u n) (x n)) (hv : ∀ n, g (v n) (y n))
    (k : ∀ n : ℕ, dist (u n) (v n) ≤ C / (n + 1)) (h : ∀ n, ε ≤ dist (x n) (y n)) : ¬ PartialUnary.UniformlyContinuous g :=
  not_uniform_part ε e fun δ d => by
    obtain ⟨n, l⟩ := soon (C := C) d
    exact ⟨u n, v n, x n, y n, hu n, hv n, (k n).trans_lt l, h n⟩

open Filter Topology in
/-- A function that grows without end near some number. -/
theorem blows_up {D : S → Prop} {f : S → S} (l : Filter S) [NeBot l] (c o : S) (hl : l ≤ 𝓝 c) (d : ∀ᶠ a in l, D a)
    (t : Tendsto (fun a => dist (f a) o) l atTop) : ¬ PartialUnary.UniformlyContinuous fun a b => D a ∧ f a = b :=
  not_uniform_part 1 one_pos fun δ p => by
    have near : ∀ᶠ a in l, dist a c < δ / 2 := hl (Metric.ball_mem_nhds c (half_pos p))
    obtain ⟨a, ha, ka⟩ := (d.and near).exists
    obtain ⟨b, ⟨hb, kb⟩, m⟩ := ((d.and near).and (t.eventually_ge_atTop (dist (f a) o + 1))).exists
    refine ⟨a, b, f a, f b, ⟨ha, rfl⟩, ⟨hb, rfl⟩, ?_, ?_⟩
    · have := dist_triangle_right a b c; linarith
    · have := dist_triangle_left (f b) o (f a); linarith

/-- What a function does along a line says something about the whole function. -/
theorem through {φ ψ : ℝ → S} {r : ℝ → ℝ → Prop} (hφ : ∀ a b, dist (φ a) (φ b) = dist a b) (hψ : ∀ a b, dist (ψ a) (ψ b) = dist a b)
    (h : ∀ a x, r a x → g (φ a) (ψ x)) (n : ¬ PartialUnary.UniformlyContinuous r) : ¬ PartialUnary.UniformlyContinuous g := fun ⟨f, i, u⟩ =>
  n (uniform_of fun ε e => by
    obtain ⟨δ, d, l⟩ := Metric.uniformContinuousOn_iff.mp u ε e
    exact ⟨δ, d, fun a b x y ha hb k => by
      have := l (φ a) ⟨_, h a x ha⟩ (φ b) ⟨_, h b y hb⟩ (by rwa [hφ])
      rwa [i _ _ (h a x ha), i _ _ (h b y hb), hψ] at this⟩)
theorem through_total {φ ψ : ℝ → S} {r : ℝ → ℝ} (hφ : ∀ a b, dist (φ a) (φ b) = dist a b) (hψ : ∀ a b, dist (ψ a) (ψ b) = dist a b)
    (h : ∀ a, f (φ a) = ψ (r a)) (n : ¬ Unary.UniformlyContinuous r) : ¬ Unary.UniformlyContinuous f := fun u =>
  n (Metric.uniformContinuous_iff.mpr fun ε e => by
    obtain ⟨δ, d, l⟩ := Metric.uniformContinuous_iff.mp u ε e
    exact ⟨δ, d, fun {a b} k => by have := l (show dist (φ a) (φ b) < δ by rwa [hφ]); rwa [h, h, hψ] at this⟩)

/-- A function that grows like a square, or faster, is not uniformly continuous. -/
theorem quadratic {f : ℝ → ℝ} (C : ℝ) (c0 : 0 ≤ C) (h : ∀ x, 0 ≤ x → x ^ 2 ≤ C * (|f x| + 1)) : ¬ Unary.UniformlyContinuous f := fun u => by
  obtain ⟨δ, d, l⟩ := Metric.uniformContinuous_iff.mp u 1 one_pos
  have step : ∀ n : ℕ, |f (n * (δ / 2))| ≤ |f 0| + n := fun n => by
    induction n with
    | zero => simp
    | succ n ih =>
      have k := l (a := (n + 1 : ℕ) * (δ / 2)) (b := n * (δ / 2)) (by
        rw [Real.dist_eq, show ((n + 1 : ℕ) : ℝ) * (δ / 2) - n * (δ / 2) = δ / 2 by push_cast; ring, abs_of_pos (half_pos d)]
        exact half_lt_self d)
      rw [Real.dist_eq] at k
      have := abs_sub_abs_le_abs_sub (f ((n + 1 : ℕ) * (δ / 2))) (f (n * (δ / 2)))
      push_cast at *; linarith
  have e : 0 < (δ / 2) ^ 2 := by positivity
  obtain ⟨n, k⟩ := exists_nat_gt ((C * (|f 0| + 2)) / (δ / 2) ^ 2)
  rw [div_lt_iff₀ e] at k
  have a := h ((n + 1 : ℕ) * (δ / 2)) (by positivity)
  have b := mul_le_mul_of_nonneg_left (step (n + 1)) c0
  have z := abs_nonneg (f 0)
  rw [mul_pow] at a
  push_cast at a b
  have n0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  nlinarith [mul_nonneg n0 (sub_nonneg.mpr k.le), mul_nonneg c0 n0, mul_nonneg (mul_nonneg c0 z) n0]

end Odbas.Steepness
