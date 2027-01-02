import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Sets.Opens
import Odbas
import Odbas.OpenSets

/-! (𝒪(ℝ), ¬…) -/

namespace unary.open_sets.not
open Odbas

theorem well_defined :
    Unary.WellDefined ((·ᶜ) : TopologicalSpace.Opens ℝ → TopologicalSpace.Opens ℝ) :=
  by rintro a b rfl; rfl

theorem closed : Unary.Closed ((·ᶜ) : TopologicalSpace.Opens ℝ → TopologicalSpace.Opens ℝ) :=
  fun _ => ⟨_, rfl⟩

theorem has_fixed_point :
    ¬ Unary.HasFixedPoint ((·ᶜ) : TopologicalSpace.Opens ℝ → TopologicalSpace.Opens ℝ) :=
  fun ⟨a, h⟩ => by
  have : Nontrivial OpenSets.Open := ⟨⊥, ⊤, OpenSets.ne⟩; exact compl_ne_self h

theorem identity : ¬ Unary.Identity ((·ᶜ) : TopologicalSpace.Opens ℝ → TopologicalSpace.Opens ℝ) :=
  fun h => OpenSets.ne (by simpa using h ⊤)

theorem anti_identity :
    Unary.AntiIdentity ((·ᶜ) : TopologicalSpace.Opens ℝ → TopologicalSpace.Opens ℝ) :=
  fun a h => absurd h (by
  have : Nontrivial OpenSets.Open := ⟨⊥, ⊤, OpenSets.ne⟩; exact compl_ne_self)

theorem constant : ¬ Unary.Constant ((·ᶜ) : TopologicalSpace.Opens ℝ → TopologicalSpace.Opens ℝ) :=
  fun h => OpenSets.ne (by simpa using h ⊤ ⊥)

theorem involutive : ¬ Unary.Involutive ((·ᶜ) : TopologicalSpace.Opens ℝ → TopologicalSpace.Opens ℝ) :=
  UnaryPart.involutive OpenSets.five_not (by decide)

theorem idempotent : ¬ Unary.Idempotent ((·ᶜ) : TopologicalSpace.Opens ℝ → TopologicalSpace.Opens ℝ) :=
  fun h => OpenSets.ne (by simpa using h ⊤)

theorem unipotent : ¬ Unary.Unipotent ((·ᶜ) : TopologicalSpace.Opens ℝ → TopologicalSpace.Opens ℝ) :=
  fun h => OpenSets.ne (by simpa using h ⊤ ⊥)

theorem potent : Unary.Potent ((·ᶜ) : TopologicalSpace.Opens ℝ → TopologicalSpace.Opens ℝ) :=
  fun a => ⟨1, compl_compl_compl a⟩

theorem injective : ¬ Unary.Injective ((·ᶜ) : TopologicalSpace.Opens ℝ → TopologicalSpace.Opens ℝ) :=
  UnaryPart.injective OpenSets.five_not (by decide)

theorem surjective : ¬ Unary.Surjective ((·ᶜ) : TopologicalSpace.Opens ℝ → TopologicalSpace.Opens ℝ) :=
  fun h => by
  obtain ⟨x, e⟩ := h (OpenSets.left ⊔ OpenSets.right)
  have e : xᶜ = OpenSets.left ⊔ OpenSets.right := e
  have k := compl_compl_compl x
  rw [e, OpenSets.not_both, compl_bot] at k; exact OpenSets.both_ne k.symm

end unary.open_sets.not
