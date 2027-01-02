import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Sets.Opens
import Odbas
import Odbas.OpenSets

/-! (𝒪(ℝ), id) -/

namespace unary.open_sets.id
open Odbas

theorem well_defined : Unary.WellDefined (id : TopologicalSpace.Opens ℝ → TopologicalSpace.Opens ℝ) :=
  by rintro a b rfl; rfl

theorem closed : Unary.Closed (id : TopologicalSpace.Opens ℝ → TopologicalSpace.Opens ℝ) :=
  fun _ => ⟨_, rfl⟩

theorem has_fixed_point :
    Unary.HasFixedPoint (id : TopologicalSpace.Opens ℝ → TopologicalSpace.Opens ℝ) :=
  ⟨⊥, rfl⟩

theorem has_unique_fixed_point :
    ¬ Unary.HasUniqueFixedPoint (id : TopologicalSpace.Opens ℝ → TopologicalSpace.Opens ℝ) :=
  fun ⟨x, _, u⟩ => OpenSets.ne ((u ⊥ rfl).trans (u ⊤ rfl).symm)

theorem identity : Unary.Identity (id : TopologicalSpace.Opens ℝ → TopologicalSpace.Opens ℝ) :=
  fun _ => rfl

theorem anti_identity :
    ¬ Unary.AntiIdentity (id : TopologicalSpace.Opens ℝ → TopologicalSpace.Opens ℝ) :=
  fun h => OpenSets.ne (by simpa using h ⊤)

theorem constant : ¬ Unary.Constant (id : TopologicalSpace.Opens ℝ → TopologicalSpace.Opens ℝ) :=
  fun h => OpenSets.ne (by simpa using h ⊤ ⊥)

theorem involutive : Unary.Involutive (id : TopologicalSpace.Opens ℝ → TopologicalSpace.Opens ℝ) :=
  fun _ => rfl

theorem idempotent : Unary.Idempotent (id : TopologicalSpace.Opens ℝ → TopologicalSpace.Opens ℝ) :=
  fun _ => rfl

theorem unipotent : ¬ Unary.Unipotent (id : TopologicalSpace.Opens ℝ → TopologicalSpace.Opens ℝ) :=
  fun h => OpenSets.ne (by simpa using h ⊤ ⊥)

theorem surjective : Unary.Surjective (id : TopologicalSpace.Opens ℝ → TopologicalSpace.Opens ℝ) :=
  fun _ => ⟨_, rfl⟩

end unary.open_sets.id
