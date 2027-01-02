import Mathlib.SetTheory.ZFC.Basic
import Odbas.Between
import Odbas.NearMisses
import Odbas.RelationMoves
import Odbas.Sets
import Odbas.Sizes

/-! (Set, ⊉) -/

namespace endorelation.set.not_superset
open Odbas Odbas.Sets

theorem universal : ¬ Endorelation.Universal (fun a b : ZFSet.{0} => ¬ a ⊇ b) := fun h => by
  simpa using h (of false false false) (of false false false)

theorem empty : ¬ Endorelation.Empty (fun a b : ZFSet.{0} => ¬ a ⊇ b) := fun h => by
  simpa using h (of false false false) (of true false false)

theorem identity : ¬ Endorelation.Identity (fun a b : ZFSet.{0} => ¬ a ⊇ b) := fun h => by
  simpa using h (of false false false) (of false false false)

theorem anti_identity : ¬ Endorelation.AntiIdentity (fun a b : ZFSet.{0} => ¬ a ⊇ b) :=
  fun h => by
  simpa using h (of true false false) (of false false false)

theorem reflexive : ¬ Endorelation.Reflexive (fun a b : ZFSet.{0} => ¬ a ⊇ b) := fun h => by
  simpa using h (of false false false)

theorem anti_reflexive : Endorelation.AntiReflexive (fun a b : ZFSet.{0} => ¬ a ⊇ b) :=
  fun _ h => h subset_rfl

theorem coreflexive : ¬ Endorelation.Coreflexive (fun a b : ZFSet.{0} => ¬ a ⊇ b) := fun h => by
  simpa using h (of false false false) (of true false false)

theorem left_quasi_reflexive :
    ¬ Endorelation.LeftQuasiReflexive (fun a b : ZFSet.{0} => ¬ a ⊇ b) := fun h => by
  simpa using h (of false false false) (of true false false)

theorem right_quasi_reflexive :
    ¬ Endorelation.RightQuasiReflexive (fun a b : ZFSet.{0} => ¬ a ⊇ b) := fun h => by
  simpa using h (of false false false) (of true false false)

theorem symmetric : ¬ Endorelation.Symmetric (fun a b : ZFSet.{0} => ¬ a ⊇ b) := fun h => by
  simpa using h (of false false false) (of true false false)

theorem asymmetric : ¬ Endorelation.Asymmetric (fun a b : ZFSet.{0} => ¬ a ⊇ b) := fun h => by
  simpa using h (of true false false) (of false true false)

theorem anti_symmetric : ¬ Endorelation.AntiSymmetric (fun a b : ZFSet.{0} => ¬ a ⊇ b) :=
  fun h => by
  simpa using h (of true false false) (of false true false)

theorem transitive : ¬ Endorelation.Transitive (fun a b : ZFSet.{0} => ¬ a ⊇ b) := fun h => by
  simpa using h (of true false false) (of false true false) (of true false false)

theorem anti_transitive : ¬ Endorelation.AntiTransitive (fun a b : ZFSet.{0} => ¬ a ⊇ b) :=
  fun h => by
  simpa using h (of false false false) (of true false false) (of false true false)

theorem cotransitive : Endorelation.Cotransitive (fun a b : ZFSet.{0} => ¬ a ⊇ b) :=
  fun a b c h => by
  by_contra n
  push Not at n
  exact h (subset_trans n.2 n.1)

theorem quasi_transitive : Endorelation.QuasiTransitive (fun a b : ZFSet.{0} => ¬ a ⊇ b) :=
  fun a b c h₁ h₂ h₃ h₄ => by
  push Not at h₃ h₄
  exact ⟨fun h => h₁ (subset_trans h₄ h), not_not.mpr (subset_trans h₃ h₄)⟩

theorem transitivity_of_incomparability :
    Endorelation.TransitivityOfIncomparability (fun a b : ZFSet.{0} => ¬ a ⊇ b) :=
  fun a b c h₁ h₂ => by
  push Not at h₁ h₂ ⊢
  exact ⟨subset_trans h₂.1 h₁.1, subset_trans h₁.2 h₂.2⟩

theorem left_total : Endorelation.LeftTotal (fun a b : ZFSet.{0} => ¬ a ⊇ b) :=
  fun a => ⟨{a}, not_subset_self _ (ZFSet.mem_singleton.mpr rfl)⟩

theorem right_total : ¬ Endorelation.RightTotal (fun a b : ZFSet.{0} => ¬ a ⊇ b) :=
  fun h => have ⟨x, hx⟩ := h ∅; hx (ZFSet.empty_subset x)

theorem right_total_except : Endorelation.Except.RightTotal (fun a b : ZFSet.{0} => ¬ a ⊇ b) ∅ :=
  fun a h => ⟨∅, Sets.not_subset_empty h⟩

theorem left_unique : ¬ Endorelation.LeftUnique (fun a b : ZFSet.{0} => ¬ a ⊇ b) := fun h => by
  simpa using h (of false false false) (of true false false) (of false true false)

theorem right_unique : ¬ Endorelation.RightUnique (fun a b : ZFSet.{0} => ¬ a ⊇ b) := fun h => by
  simpa using h (of false false false) (of true false false) (of false true false)

theorem left_euclidean : ¬ Endorelation.LeftEuclidean (fun a b : ZFSet.{0} => ¬ a ⊇ b) :=
  fun h => by
  simpa using h (of true false false) (of false false false) (of false false false)

theorem right_euclidean : ¬ Endorelation.RightEuclidean (fun a b : ZFSet.{0} => ¬ a ⊇ b) :=
  fun h => by
  simpa using h (of false false false) (of true false false) (of true false false)

theorem downward_directed : ¬ Endorelation.DownwardDirected (fun a b : ZFSet.{0} => ¬ a ⊇ b) :=
  fun h => have ⟨x, hx, _⟩ := h ∅ ∅; hx (ZFSet.empty_subset x)

theorem downward_directed_except :
    Endorelation.Except.DownwardDirected (fun a b : ZFSet.{0} => ¬ a ⊇ b) ∅ :=
  fun a b h k => ⟨∅, Sets.not_subset_empty h, Sets.not_subset_empty k⟩

theorem dense : Endorelation.Dense (fun a b : ZFSet.{0} => ¬ a ⊇ b) :=
  fun _ _ h => (exists_between h).imp fun _ h => ⟨h.2, h.1⟩

theorem complete : Endorelation.Complete (fun a b : ZFSet.{0} => ¬ a ⊇ b) := fun a b n => by
  by_contra h
  push Not at h
  exact n (subset_antisymm h.2 h.1)

theorem comparable : ¬ Endorelation.Comparable (fun a b : ZFSet.{0} => ¬ a ⊇ b) := fun h => by
  simpa using h (of false false false) (of false false false)

theorem incomparable : ¬ Endorelation.Incomparable (fun a b : ZFSet.{0} => ¬ a ⊇ b) :=
  fun h => by
  simpa using h (of false false false) (of true false false)

theorem trichotomous : ¬ Endorelation.Trichotomous (fun a b : ZFSet.{0} => ¬ a ⊇ b) :=
  fun h => by
  simpa using h (of true false false) (of false true false)


theorem has_least : ¬ Endorelation.HasLeast (fun a b : ZFSet.{0} => ¬ a ⊇ b) :=
  fun ⟨m, h⟩ => h m subset_rfl

theorem has_least_except : Endorelation.Except.HasLeast (fun a b : ZFSet.{0} => ¬ a ⊇ b) ∅ :=
  ⟨∅, fun a h => Sets.not_subset_empty h⟩

theorem has_greatest : ¬ Endorelation.HasGreatest (fun a b : ZFSet.{0} => ¬ a ⊇ b) :=
  fun ⟨m, h⟩ => h m subset_rfl

theorem difunctional : ¬ Endorelation.Difunctional (fun a b : ZFSet.{0} => ¬ a ⊇ b) :=
  fun h => by
  simpa using h (of true false false) (of false true false) (of false false false) (of true false false)

theorem upward_directed : Endorelation.UpwardDirected (fun a b : ZFSet.{0} => ¬ a ⊇ b) :=
  fun a b =>
  ⟨{a ∪ b}, fun h => ZFSet.mem_irrefl _ (subset_union_left a b (h (ZFSet.mem_singleton.mpr rfl))),
    fun h => ZFSet.mem_irrefl _ (subset_union_right a b (h (ZFSet.mem_singleton.mpr rfl)))⟩

theorem set_like : ¬ Endorelation.SetLike (fun a b : ZFSet.{0} => ¬ a ⊇ b) :=
  too_many (a := {∅}) (fun x => {{x}}) double_injective fun x h =>
  empty_notMem x (h (ZFSet.mem_singleton.mpr rfl))

theorem semitransitive : ¬ Endorelation.Semitransitive (fun a b : ZFSet.{0} => ¬ a ⊇ b) :=
  fun h => by
  simpa using h (of true false false) (of false true false) (of true false false) (of true false false)

/-- The sets {{∅}}, {{{∅}}}…: one for each set. None has ∅ in it. -/
private def one (x : ZFSet.{0}) : ZFSet.{0} := {{x}}
private theorem one_injective : Function.Injective one := fun x y h =>
  ZFSet.singleton_injective (ZFSet.singleton_injective h)
private theorem one_ne (x : ZFSet.{0}) : ({x} : ZFSet) ≠ ∅ := fun h => ZFSet.notMem_empty x (h ▸ ZFSet.mem_singleton.mpr rfl)
private theorem not_empty_mem (x : ZFSet.{0}) : ∅ ∉ one x := fun h => one_ne x (ZFSet.mem_singleton.mp h).symm
private theorem not_sub (x : ZFSet.{0}) : ¬ {∅} ⊆ one x := fun h => not_empty_mem x (h (ZFSet.mem_singleton.mpr rfl))
private theorem not_sub_empty (x : ZFSet.{0}) : ¬ one x ⊆ ∅ := fun h => ZFSet.notMem_empty _ (h (ZFSet.mem_singleton.mpr rfl))

theorem locally_finite : ¬ Endorelation.LocallyFinite (fun a b : ZFSet.{0} => ¬ a ⊇ b) :=
  Between.infinite ∅ {∅} one one_injective fun x => ⟨not_sub_empty x, not_sub x⟩

theorem rigid : ¬ Endorelation.Rigid (fun a b : ZFSet.{0} => ¬ a ⊇ b) :=
  (RelationMoves.sets.conv.compl).not_rigid

theorem circular : ¬ Endorelation.Circular (fun a b : ZFSet.{0} => ¬ a ⊇ b) :=
  fun h => by
    have x : ({∅} : ZFSet.{0}) ≠ ∅ := Sets.singleton_ne_empty ∅
    have p : ¬ ({∅} : ZFSet.{0}) ⊆ {{∅}} := fun k => x (ZFSet.mem_singleton.mp (k (ZFSet.mem_singleton.mpr rfl))).symm
    have q : ¬ ({{∅}} : ZFSet.{0}) ⊆ {∅} := fun k => x (ZFSet.mem_singleton.mp (k (ZFSet.mem_singleton.mpr rfl)))
    first
      | exact h {∅} {{∅}} {∅} p q (fun _ k => k)
      | exact h {∅} {{∅}} {∅} q p (fun _ k => k)

end endorelation.set.not_superset
