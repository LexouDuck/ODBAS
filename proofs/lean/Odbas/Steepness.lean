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

end Odbas.Steepness
