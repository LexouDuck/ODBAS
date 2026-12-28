import Mathlib.SetTheory.ZFC.Basic
import Odbas.Sets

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

theorem semi_relatable_1 : ¬ Endorelation.SemiRelatable1 (fun a b : ZFSet.{0} => ¬ a ⊇ b) :=
  fun h => by
  simpa using h (of true false false) (of true true false) (of false false false) (of true false false)

theorem has_least : ¬ Endorelation.HasLeast (fun a b : ZFSet.{0} => ¬ a ⊇ b) :=
  fun ⟨m, h⟩ => h m subset_rfl

theorem has_greatest : ¬ Endorelation.HasGreatest (fun a b : ZFSet.{0} => ¬ a ⊇ b) :=
  fun ⟨m, h⟩ => h m subset_rfl

end endorelation.set.not_superset
