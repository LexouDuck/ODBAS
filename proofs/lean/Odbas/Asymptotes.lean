import Mathlib.Analysis.Complex.Basic
import Mathlib.Order.Filter.AtTopBot.Archimedean
import Mathlib.Topology.Instances.Rat
import Odbas.PartialUnary

/-! The lines that a curve gets as close to as one wants.

One can get close to a real number from two sides, and go to infinity in two ways: +∞ and −∞. An
asymptote only has to be there for one of them. Among the complex numbers, there is only one infinity,
which is far from 0 in all directions. Among the whole numbers, one cannot get close to a number
without being there, so that no function has a vertical asymptote. -/

namespace Odbas
open Filter Topology Bornology

/-- The ways to get close to an element of S without reaching it, and to go to infinity. -/
class Directions (S : Type*) [PseudoMetricSpace S] where
  near : S → Set (Filter S)
  far : Set (Filter S)
  near_le : ∀ a, ∀ l ∈ near a, l ≤ 𝓝[≠] a
  far_le : ∀ l ∈ far, l ≤ cobounded S
  far_neBot : ∀ l ∈ far, NeBot l
  far_nonempty : far.Nonempty

private theorem sides {S : Type*} [Preorder S] [TopologicalSpace S] (a : S) (l : Filter S) (h : l ∈ ({𝓝[<] a, 𝓝[>] a} : Set (Filter S))) :
    l ≤ 𝓝[≠] a := by
  rcases h with rfl | rfl
  · exact nhdsWithin_mono a fun _ => ne_of_lt
  · exact nhdsWithin_mono a fun _ => ne_of_gt

instance : Directions ℕ where
  near a := {𝓝[<] a, 𝓝[>] a}
  far := {atTop}
  near_le := sides
  far_le := by rintro _ rfl; rw [← Nat.cofinite_eq_atTop]; exact Metric.cobounded_eq_cocompact (α := ℕ) ▸ (cocompact_eq_cofinite ℕ).ge
  far_neBot := by rintro _ rfl; exact atTop_neBot
  far_nonempty := ⟨_, rfl⟩

instance : Directions ℤ where
  near a := {𝓝[<] a, 𝓝[>] a}
  far := {atTop, atBot}
  near_le := sides
  far_le := by
    have h : cobounded ℤ = atBot ⊔ atTop := by rw [Metric.cobounded_eq_cocompact, cocompact_eq_cofinite, Int.cofinite_eq]
    rintro _ (rfl | rfl) <;> rw [h]
    exacts [le_sup_right, le_sup_left]
  far_neBot := by rintro _ (rfl | rfl) <;> infer_instance
  far_nonempty := ⟨_, Set.mem_insert _ _⟩

instance : Directions ℚ where
  near a := {𝓝[<] a, 𝓝[>] a}
  far := {atTop, atBot}
  near_le := sides
  far_le := by
    have h (l : Filter ℚ) (t : Tendsto (fun x : ℚ => |x|) l atTop) : l ≤ cobounded ℚ := by
      rw [← tendsto_id', ← tendsto_norm_atTop_iff_cobounded]
      have := (tendsto_ratCast_atTop_iff (R := ℝ)).mpr t
      exact this.congr fun x => by rw [id, ← Rat.norm_cast_real, Real.norm_eq_abs, Rat.cast_abs]
    rintro _ (rfl | rfl)
    exacts [h _ tendsto_abs_atTop_atTop, h _ tendsto_abs_atBot_atTop]
  far_neBot := by rintro _ (rfl | rfl) <;> infer_instance
  far_nonempty := ⟨_, Set.mem_insert _ _⟩

instance : Directions ℝ where
  near a := {𝓝[<] a, 𝓝[>] a}
  far := {atTop, atBot}
  near_le := sides
  far_le := by
    rintro _ (rfl | rfl) <;> rw [Metric.cobounded_eq_cocompact, cocompact_eq_atBot_atTop]
    exacts [le_sup_right, le_sup_left]
  far_neBot := by rintro _ (rfl | rfl) <;> infer_instance
  far_nonempty := ⟨_, Set.mem_insert _ _⟩

noncomputable instance : Directions ℂ where
  near a := {𝓝[≠] a}
  far := {cobounded ℂ}
  near_le := by rintro _ _ rfl; exact le_rfl
  far_le := by rintro _ rfl; exact le_rfl
  far_neBot := by rintro _ rfl; infer_instance
  far_nonempty := ⟨_, rfl⟩

namespace Unary
variable {S : Type*} (f : S → S) [PseudoMetricSpace S] [Directions S]

abbrev VerticallyAsymptotic : Prop :=
  ∃ a : S, ∃ l ∈ Directions.near a, NeBot l ∧ ∃ m ∈ Directions.far, Tendsto f l m
abbrev HorizontallyAsymptotic : Prop := ∃ y, ∃ l ∈ Directions.far, Tendsto f l (𝓝 y)
abbrev ObliquelyAsymptotic [Zero S] [Add S] [Mul S] : Prop :=
  ∃ m n, m ≠ 0 ∧ ∃ l ∈ Directions.far, Tendsto (fun x => dist (f x) (m * x + n)) l (𝓝 0)

end Unary

/-! For a function that is not defined everywhere, the limits are taken among the numbers for which it
is, which must be there as far, or as close, as one wants. -/

namespace PartialUnary
variable {S : Type*} (f : S → S → Prop)

/-- `f(x)` tends to `m` when `x` tends to `l`. -/
abbrev Tends (l m : Filter S) : Prop := (∃ᶠ a in l, ∃ x, f a x) ∧ ∀ u ∈ m, ∀ᶠ a in l, ∀ x, f a x → x ∈ u

variable [PseudoMetricSpace S] [Directions S]

abbrev VerticallyAsymptotic : Prop := ∃ a : S, ∃ l ∈ Directions.near a, ∃ m ∈ Directions.far, Tends f l m
abbrev HorizontallyAsymptotic : Prop := ∃ y, ∃ l ∈ Directions.far, Tends f l (𝓝 y)
abbrev ObliquelyAsymptotic [Zero S] [Add S] [Mul S] : Prop :=
  ∃ m n, m ≠ 0 ∧ ∃ l ∈ Directions.far, (∃ᶠ a in l, ∃ x, f a x) ∧
    ∀ ε : ℝ, 0 < ε → ∀ᶠ a in l, ∀ x, f a x → dist x (m * a + n) < ε

/-! For a function that is defined everywhere, this says the same. -/

theorem tends_graph {f : S → S} {l m : Filter S} : Tends (graph f) l m ↔ NeBot l ∧ Tendsto f l m := by
  simp only [Tends, graph, exists_eq', forall_eq', frequently_true_iff_neBot, tendsto_def]; rfl
theorem vertically_graph {f : S → S} : VerticallyAsymptotic (graph f) ↔ Unary.VerticallyAsymptotic f := by
  simp only [VerticallyAsymptotic, Unary.VerticallyAsymptotic, tends_graph]
  exact exists_congr fun a => exists_congr fun l => and_congr_right fun _ =>
    ⟨fun ⟨m, h, n, t⟩ => ⟨n, m, h, t⟩, fun ⟨n, m, h, t⟩ => ⟨m, h, n, t⟩⟩
theorem horizontally_graph {f : S → S} : HorizontallyAsymptotic (graph f) ↔ Unary.HorizontallyAsymptotic f := by
  simp only [HorizontallyAsymptotic, Unary.HorizontallyAsymptotic, tends_graph]
  exact exists_congr fun a => exists_congr fun l => and_congr_right fun h => and_iff_right (Directions.far_neBot l h)
theorem obliquely_graph [Zero S] [Add S] [Mul S] {f : S → S} : ObliquelyAsymptotic (graph f) ↔ Unary.ObliquelyAsymptotic f := by
  simp only [ObliquelyAsymptotic, Unary.ObliquelyAsymptotic, graph, exists_eq', forall_eq', frequently_true_iff_neBot]
  refine exists_congr fun m => exists_congr fun n => and_congr_right fun _ => exists_congr fun l => and_congr_right fun h =>
    (and_iff_right (Directions.far_neBot l h)).trans ?_
  rw [Metric.tendsto_nhds]
  simp only [dist_zero_right, Real.norm_eq_abs, abs_of_nonneg dist_nonneg]

end PartialUnary
end Odbas
