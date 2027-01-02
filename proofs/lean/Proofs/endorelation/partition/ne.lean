import Odbas.Between
import Odbas.Partitions
import Odbas.Relations
import Odbas.Sizes

/-! (Part(X), ≠) -/

namespace endorelation.partition.ne
open Odbas

private theorem pair : (⊥ : Setoid Bool) ≠ ⊤ := Partitions.bool_ne
private theorem two : ∀ x : Setoid Bool, x = (⊥ : Setoid Bool) ∨ x = ⊤ := fun x => by
  by_cases h : x true false
  · refine .inr (Setoid.ext fun a b => ⟨fun _ => trivial, fun _ => ?_⟩)
    cases a <;> cases b <;> first | exact x.refl' _ | exact h | exact x.symm' h
  · refine .inl (Setoid.ext fun a b => ⟨fun k => ?_, fun k => ?_⟩)
    · cases a <;> cases b <;> first | rfl | exact absurd k h | exact absurd (x.symm' k) h
    · obtain rfl := k; exact x.refl' _
private instance : Subsingleton (Setoid Empty) := ⟨fun _ _ => Setoid.ext fun x => x.elim⟩

theorem universal :
    ∀ (X : Type), ¬ Endorelation.Universal ((· ≠ ·) : Setoid X → Setoid X → Prop) :=
  fun X => Relations.Ne.not_universal

theorem empty : ¬ ∀ (X : Type), Endorelation.Empty ((· ≠ ·) : Setoid X → Setoid X → Prop) :=
  fun h => Relations.Ne.not_empty (S := Setoid ℕ) (h ℕ)

theorem identity : ∀ (X : Type), ¬ Endorelation.Identity ((· ≠ ·) : Setoid X → Setoid X → Prop) :=
  fun X => Relations.Ne.not_identity

theorem anti_identity :
    ∀ (X : Type), Endorelation.AntiIdentity ((· ≠ ·) : Setoid X → Setoid X → Prop) :=
  fun X => Relations.Ne.anti_identity

theorem reflexive :
    ∀ (X : Type), ¬ Endorelation.Reflexive ((· ≠ ·) : Setoid X → Setoid X → Prop) :=
  fun X => Relations.Ne.not_reflexive

theorem anti_reflexive :
    ∀ (X : Type), Endorelation.AntiReflexive ((· ≠ ·) : Setoid X → Setoid X → Prop) :=
  fun X => Relations.Ne.anti_reflexive

theorem coreflexive :
    ¬ ∀ (X : Type), Endorelation.Coreflexive ((· ≠ ·) : Setoid X → Setoid X → Prop) :=
  fun h => Relations.Ne.not_coreflexive (S := Setoid ℕ) (h ℕ)

theorem anti_coreflexive :
    ∀ (X : Type), Endorelation.AntiCoreflexive ((· ≠ ·) : Setoid X → Setoid X → Prop) :=
  fun X => Relations.Ne.anti_coreflexive

theorem left_quasi_reflexive :
    ¬ ∀ (X : Type), Endorelation.LeftQuasiReflexive ((· ≠ ·) : Setoid X → Setoid X → Prop) :=
  fun h => Relations.Ne.not_left_quasi_reflexive (S := Setoid ℕ) (h ℕ)

theorem right_quasi_reflexive :
    ¬ ∀ (X : Type), Endorelation.RightQuasiReflexive ((· ≠ ·) : Setoid X → Setoid X → Prop) :=
  fun h => Relations.Ne.not_right_quasi_reflexive (S := Setoid ℕ) (h ℕ)

theorem symmetric : ∀ (X : Type), Endorelation.Symmetric ((· ≠ ·) : Setoid X → Setoid X → Prop) :=
  fun X => Relations.Ne.symmetric

theorem asymmetric :
    ¬ ∀ (X : Type), Endorelation.Asymmetric ((· ≠ ·) : Setoid X → Setoid X → Prop) :=
  fun h => Relations.Ne.not_asymmetric (S := Setoid ℕ) (h ℕ)

theorem anti_symmetric :
    ¬ ∀ (X : Type), Endorelation.AntiSymmetric ((· ≠ ·) : Setoid X → Setoid X → Prop) :=
  fun h => Relations.Ne.not_anti_symmetric (S := Setoid ℕ) (h ℕ)

theorem anti_asymmetric :
    ∀ (X : Type), Endorelation.AntiAsymmetric ((· ≠ ·) : Setoid X → Setoid X → Prop) :=
  fun X => Relations.Ne.anti_asymmetric

theorem transitive :
    ¬ ∀ (X : Type), Endorelation.Transitive ((· ≠ ·) : Setoid X → Setoid X → Prop) :=
  fun h => Relations.Ne.not_transitive (S := Setoid ℕ) (h ℕ)

theorem anti_transitive :
    ¬ ∀ (X : Type), Endorelation.AntiTransitive ((· ≠ ·) : Setoid X → Setoid X → Prop) :=
  fun h => Relations.Ne.not_anti_transitive (S := Setoid ℕ) (h ℕ)

theorem cotransitive :
    ∀ (X : Type), Endorelation.Cotransitive ((· ≠ ·) : Setoid X → Setoid X → Prop) :=
  fun X => Relations.Ne.cotransitive

theorem quasi_transitive :
    ∀ (X : Type), Endorelation.QuasiTransitive ((· ≠ ·) : Setoid X → Setoid X → Prop) :=
  fun X => Relations.Ne.quasi_transitive

theorem transitivity_of_incomparability :
    ∀ (X : Type), Endorelation.TransitivityOfIncomparability ((· ≠ ·) : Setoid X → Setoid X → Prop) :=
  fun X => Relations.Ne.transitivity_of_incomparability

theorem well_founded :
    ¬ ∀ (X : Type), Endorelation.WellFounded ((· ≠ ·) : Setoid X → Setoid X → Prop) :=
  fun h => Relations.Ne.not_well_founded (S := Setoid ℕ) (h ℕ)

theorem left_total :
    ¬ ∀ (X : Type), Endorelation.LeftTotal ((· ≠ ·) : Setoid X → Setoid X → Prop) :=
  fun h => Relations.Ne.not_left_total_of_one (S := Setoid Empty) (h Empty)

theorem right_total :
    ¬ ∀ (X : Type), Endorelation.RightTotal ((· ≠ ·) : Setoid X → Setoid X → Prop) :=
  fun h => Relations.Ne.not_right_total_of_one (S := Setoid Empty) (h Empty)

theorem left_unique :
    ¬ ∀ (X : Type), Endorelation.LeftUnique ((· ≠ ·) : Setoid X → Setoid X → Prop) :=
  fun h => Relations.Ne.not_left_unique (S := Setoid ℕ) (h ℕ)

theorem right_unique :
    ¬ ∀ (X : Type), Endorelation.RightUnique ((· ≠ ·) : Setoid X → Setoid X → Prop) :=
  fun h => Relations.Ne.not_right_unique (S := Setoid ℕ) (h ℕ)

theorem left_euclidean :
    ¬ ∀ (X : Type), Endorelation.LeftEuclidean ((· ≠ ·) : Setoid X → Setoid X → Prop) :=
  fun h => Relations.Ne.not_left_euclidean (S := Setoid ℕ) (h ℕ)

theorem right_euclidean :
    ¬ ∀ (X : Type), Endorelation.RightEuclidean ((· ≠ ·) : Setoid X → Setoid X → Prop) :=
  fun h => Relations.Ne.not_right_euclidean (S := Setoid ℕ) (h ℕ)

theorem downward_directed :
    ¬ ∀ (X : Type), Endorelation.DownwardDirected ((· ≠ ·) : Setoid X → Setoid X → Prop) :=
  fun h => Relations.Ne.not_downward_directed_of_two pair two (h Bool)

theorem upward_directed :
    ¬ ∀ (X : Type), Endorelation.UpwardDirected ((· ≠ ·) : Setoid X → Setoid X → Prop) :=
  fun h => Relations.Ne.not_upward_directed_of_two pair two (h Bool)

theorem difunctional :
    ¬ ∀ (X : Type), Endorelation.Difunctional ((· ≠ ·) : Setoid X → Setoid X → Prop) :=
  fun h => Relations.Ne.not_difunctional (S := Setoid ℕ) (h ℕ)

theorem dense : ¬ ∀ (X : Type), Endorelation.Dense ((· ≠ ·) : Setoid X → Setoid X → Prop) :=
  fun h => Relations.Ne.not_dense_of_two pair two (h Bool)

theorem complete : ∀ (X : Type), Endorelation.Complete ((· ≠ ·) : Setoid X → Setoid X → Prop) :=
  fun X => Relations.Ne.complete

theorem comparable :
    ∀ (X : Type), ¬ Endorelation.Comparable ((· ≠ ·) : Setoid X → Setoid X → Prop) :=
  fun X => Relations.Ne.not_comparable

theorem incomparable :
    ¬ ∀ (X : Type), Endorelation.Incomparable ((· ≠ ·) : Setoid X → Setoid X → Prop) :=
  fun h => Relations.Ne.not_incomparable (S := Setoid ℕ) (h ℕ)

theorem trichotomous :
    ¬ ∀ (X : Type), Endorelation.Trichotomous ((· ≠ ·) : Setoid X → Setoid X → Prop) :=
  fun h => Relations.Ne.not_trichotomous (S := Setoid ℕ) (h ℕ)

theorem ferrers : ¬ ∀ (X : Type), Endorelation.Ferrers ((· ≠ ·) : Setoid X → Setoid X → Prop) :=
  fun h => Relations.Ne.not_ferrers (S := Setoid ℕ) (h ℕ)

theorem semitransitive :
    ¬ ∀ (X : Type), Endorelation.Semitransitive ((· ≠ ·) : Setoid X → Setoid X → Prop) :=
  fun h => Relations.Ne.not_semitransitive (S := Setoid ℕ) (h ℕ)

theorem has_increasing_pair :
    ∀ (X : Type), ¬ Endorelation.HasIncreasingPair ((· ≠ ·) : Setoid X → Setoid X → Prop) :=
  fun X => Relations.Ne.not_has_increasing_pair

theorem has_least : ∀ (X : Type), ¬ Endorelation.HasLeast ((· ≠ ·) : Setoid X → Setoid X → Prop) :=
  fun X => Relations.Ne.not_has_least

theorem has_greatest :
    ∀ (X : Type), ¬ Endorelation.HasGreatest ((· ≠ ·) : Setoid X → Setoid X → Prop) :=
  fun X => Relations.Ne.not_has_greatest

theorem subsets_have_least :
    ∀ (X : Type), ¬ Endorelation.SubsetsHaveLeast ((· ≠ ·) : Setoid X → Setoid X → Prop) :=
  fun X => Relations.Ne.not_subsets_have_least

theorem set_like : ∀ (X : Type), Endorelation.SetLike ((· ≠ ·) : Setoid X → Setoid X → Prop) :=
  fun X => Endorelation.setLike _

theorem many_to_many :
    ¬ ∀ (X : Type), Endorelation.ManyToMany ((· ≠ ·) : Setoid X → Setoid X → Prop) :=
  fun h => Relations.Ne.not_many_to_many_of_one (S := Setoid Empty) (h Empty)

theorem locally_finite :
    ¬ ∀ (X : Type), Endorelation.LocallyFinite ((· ≠ ·) : Setoid X → Setoid X → Prop) :=
  fun h => Between.ne (S := Setoid ℕ) (h ℕ)

end endorelation.partition.ne
