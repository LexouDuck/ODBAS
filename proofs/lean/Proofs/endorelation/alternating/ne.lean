import Mathlib.GroupTheory.SpecificGroups.Alternating
import Odbas.Between
import Odbas.Relations
import Odbas.Sizes

/-! (Aₙ, ≠) -/

namespace endorelation.alternating.ne
open Odbas

private instance : Fact (2 ≤ 4) := ⟨by decide⟩
private instance : Fact (2 ≤ 2) := ⟨le_rfl⟩
private instance : Relations.Three (alternatingGroup (Fin 4)) := (Sizes.alternating 4).resolve_left fun h => by
  have := Fintype.card_le_one_iff_subsingleton.mpr h; revert this; decide
private instance : Subsingleton (alternatingGroup (Fin 2)) := by
  rw [← Fintype.card_le_one_iff_subsingleton]; decide

theorem universal :
    ∀ (n : ℕ) [Fact (2 ≤ n)], ¬ Endorelation.Universal ((· ≠ ·) : alternatingGroup (Fin n) → alternatingGroup (Fin n) → Prop) :=
  fun n _ => Relations.Ne.not_universal

theorem empty :
    ¬ ∀ (n : ℕ) [Fact (2 ≤ n)], Endorelation.Empty ((· ≠ ·) : alternatingGroup (Fin n) → alternatingGroup (Fin n) → Prop) :=
  fun h => Relations.Ne.not_empty (S := alternatingGroup (Fin 4)) (h 4)

theorem identity :
    ∀ (n : ℕ) [Fact (2 ≤ n)], ¬ Endorelation.Identity ((· ≠ ·) : alternatingGroup (Fin n) → alternatingGroup (Fin n) → Prop) :=
  fun n _ => Relations.Ne.not_identity

theorem anti_identity :
    ∀ (n : ℕ) [Fact (2 ≤ n)], Endorelation.AntiIdentity ((· ≠ ·) : alternatingGroup (Fin n) → alternatingGroup (Fin n) → Prop) :=
  fun n _ => Relations.Ne.anti_identity

theorem reflexive :
    ∀ (n : ℕ) [Fact (2 ≤ n)], ¬ Endorelation.Reflexive ((· ≠ ·) : alternatingGroup (Fin n) → alternatingGroup (Fin n) → Prop) :=
  fun n _ => Relations.Ne.not_reflexive

theorem anti_reflexive :
    ∀ (n : ℕ) [Fact (2 ≤ n)], Endorelation.AntiReflexive ((· ≠ ·) : alternatingGroup (Fin n) → alternatingGroup (Fin n) → Prop) :=
  fun n _ => Relations.Ne.anti_reflexive

theorem coreflexive :
    ¬ ∀ (n : ℕ) [Fact (2 ≤ n)], Endorelation.Coreflexive ((· ≠ ·) : alternatingGroup (Fin n) → alternatingGroup (Fin n) → Prop) :=
  fun h => Relations.Ne.not_coreflexive (S := alternatingGroup (Fin 4)) (h 4)

theorem anti_coreflexive :
    ∀ (n : ℕ) [Fact (2 ≤ n)], Endorelation.AntiCoreflexive ((· ≠ ·) : alternatingGroup (Fin n) → alternatingGroup (Fin n) → Prop) :=
  fun n _ => Relations.Ne.anti_coreflexive

theorem left_quasi_reflexive :
    ¬ ∀ (n : ℕ) [Fact (2 ≤ n)], Endorelation.LeftQuasiReflexive ((· ≠ ·) : alternatingGroup (Fin n) → alternatingGroup (Fin n) → Prop) :=
  fun h => Relations.Ne.not_left_quasi_reflexive (S := alternatingGroup (Fin 4)) (h 4)

theorem right_quasi_reflexive :
    ¬ ∀ (n : ℕ) [Fact (2 ≤ n)], Endorelation.RightQuasiReflexive ((· ≠ ·) : alternatingGroup (Fin n) → alternatingGroup (Fin n) → Prop) :=
  fun h => Relations.Ne.not_right_quasi_reflexive (S := alternatingGroup (Fin 4)) (h 4)

theorem symmetric :
    ∀ (n : ℕ) [Fact (2 ≤ n)], Endorelation.Symmetric ((· ≠ ·) : alternatingGroup (Fin n) → alternatingGroup (Fin n) → Prop) :=
  fun n _ => Relations.Ne.symmetric

theorem asymmetric :
    ¬ ∀ (n : ℕ) [Fact (2 ≤ n)], Endorelation.Asymmetric ((· ≠ ·) : alternatingGroup (Fin n) → alternatingGroup (Fin n) → Prop) :=
  fun h => Relations.Ne.not_asymmetric (S := alternatingGroup (Fin 4)) (h 4)

theorem anti_symmetric :
    ¬ ∀ (n : ℕ) [Fact (2 ≤ n)], Endorelation.AntiSymmetric ((· ≠ ·) : alternatingGroup (Fin n) → alternatingGroup (Fin n) → Prop) :=
  fun h => Relations.Ne.not_anti_symmetric (S := alternatingGroup (Fin 4)) (h 4)

theorem anti_asymmetric :
    ∀ (n : ℕ) [Fact (2 ≤ n)], Endorelation.AntiAsymmetric ((· ≠ ·) : alternatingGroup (Fin n) → alternatingGroup (Fin n) → Prop) :=
  fun n _ => Relations.Ne.anti_asymmetric

theorem transitive :
    ¬ ∀ (n : ℕ) [Fact (2 ≤ n)], Endorelation.Transitive ((· ≠ ·) : alternatingGroup (Fin n) → alternatingGroup (Fin n) → Prop) :=
  fun h => Relations.Ne.not_transitive (S := alternatingGroup (Fin 4)) (h 4)

theorem anti_transitive :
    ¬ ∀ (n : ℕ) [Fact (2 ≤ n)], Endorelation.AntiTransitive ((· ≠ ·) : alternatingGroup (Fin n) → alternatingGroup (Fin n) → Prop) :=
  fun h => Relations.Ne.not_anti_transitive (S := alternatingGroup (Fin 4)) (h 4)

theorem cotransitive :
    ∀ (n : ℕ) [Fact (2 ≤ n)], Endorelation.Cotransitive ((· ≠ ·) : alternatingGroup (Fin n) → alternatingGroup (Fin n) → Prop) :=
  fun n _ => Relations.Ne.cotransitive

theorem quasi_transitive :
    ∀ (n : ℕ) [Fact (2 ≤ n)], Endorelation.QuasiTransitive ((· ≠ ·) : alternatingGroup (Fin n) → alternatingGroup (Fin n) → Prop) :=
  fun n _ => Relations.Ne.quasi_transitive

theorem transitivity_of_incomparability :
    ∀ (n : ℕ) [Fact (2 ≤ n)], Endorelation.TransitivityOfIncomparability ((· ≠ ·) : alternatingGroup (Fin n) → alternatingGroup (Fin n) → Prop) :=
  fun n _ => Relations.Ne.transitivity_of_incomparability

theorem well_founded :
    ¬ ∀ (n : ℕ) [Fact (2 ≤ n)], Endorelation.WellFounded ((· ≠ ·) : alternatingGroup (Fin n) → alternatingGroup (Fin n) → Prop) :=
  fun h => Relations.Ne.not_well_founded (S := alternatingGroup (Fin 4)) (h 4)

theorem left_total :
    ¬ ∀ (n : ℕ) [Fact (2 ≤ n)], Endorelation.LeftTotal ((· ≠ ·) : alternatingGroup (Fin n) → alternatingGroup (Fin n) → Prop) :=
  fun h => Relations.Ne.not_left_total_of_one (S := alternatingGroup (Fin 2)) (h 2)

theorem right_total :
    ¬ ∀ (n : ℕ) [Fact (2 ≤ n)], Endorelation.RightTotal ((· ≠ ·) : alternatingGroup (Fin n) → alternatingGroup (Fin n) → Prop) :=
  fun h => Relations.Ne.not_right_total_of_one (S := alternatingGroup (Fin 2)) (h 2)

theorem left_unique :
    ¬ ∀ (n : ℕ) [Fact (2 ≤ n)], Endorelation.LeftUnique ((· ≠ ·) : alternatingGroup (Fin n) → alternatingGroup (Fin n) → Prop) :=
  fun h => Relations.Ne.not_left_unique (S := alternatingGroup (Fin 4)) (h 4)

theorem right_unique :
    ¬ ∀ (n : ℕ) [Fact (2 ≤ n)], Endorelation.RightUnique ((· ≠ ·) : alternatingGroup (Fin n) → alternatingGroup (Fin n) → Prop) :=
  fun h => Relations.Ne.not_right_unique (S := alternatingGroup (Fin 4)) (h 4)

theorem left_euclidean :
    ¬ ∀ (n : ℕ) [Fact (2 ≤ n)], Endorelation.LeftEuclidean ((· ≠ ·) : alternatingGroup (Fin n) → alternatingGroup (Fin n) → Prop) :=
  fun h => Relations.Ne.not_left_euclidean (S := alternatingGroup (Fin 4)) (h 4)

theorem right_euclidean :
    ¬ ∀ (n : ℕ) [Fact (2 ≤ n)], Endorelation.RightEuclidean ((· ≠ ·) : alternatingGroup (Fin n) → alternatingGroup (Fin n) → Prop) :=
  fun h => Relations.Ne.not_right_euclidean (S := alternatingGroup (Fin 4)) (h 4)

theorem downward_directed :
    ¬ ∀ (n : ℕ) [Fact (2 ≤ n)], Endorelation.DownwardDirected ((· ≠ ·) : alternatingGroup (Fin n) → alternatingGroup (Fin n) → Prop) :=
  fun h => Relations.Ne.not_downward_directed_of_one (S := alternatingGroup (Fin 2)) (h 2)

theorem upward_directed :
    ¬ ∀ (n : ℕ) [Fact (2 ≤ n)], Endorelation.UpwardDirected ((· ≠ ·) : alternatingGroup (Fin n) → alternatingGroup (Fin n) → Prop) :=
  fun h => Relations.Ne.not_upward_directed_of_one (S := alternatingGroup (Fin 2)) (h 2)

theorem difunctional :
    ¬ ∀ (n : ℕ) [Fact (2 ≤ n)], Endorelation.Difunctional ((· ≠ ·) : alternatingGroup (Fin n) → alternatingGroup (Fin n) → Prop) :=
  fun h => Relations.Ne.not_difunctional (S := alternatingGroup (Fin 4)) (h 4)

theorem dense :
    ∀ (n : ℕ) [Fact (2 ≤ n)], Endorelation.Dense ((· ≠ ·) : alternatingGroup (Fin n) → alternatingGroup (Fin n) → Prop) :=
  fun n _ => Relations.Ne.dense_unless_two (Sizes.alternating n)

theorem complete :
    ∀ (n : ℕ) [Fact (2 ≤ n)], Endorelation.Complete ((· ≠ ·) : alternatingGroup (Fin n) → alternatingGroup (Fin n) → Prop) :=
  fun n _ => Relations.Ne.complete

theorem comparable :
    ∀ (n : ℕ) [Fact (2 ≤ n)], ¬ Endorelation.Comparable ((· ≠ ·) : alternatingGroup (Fin n) → alternatingGroup (Fin n) → Prop) :=
  fun n _ => Relations.Ne.not_comparable

theorem incomparable :
    ¬ ∀ (n : ℕ) [Fact (2 ≤ n)], Endorelation.Incomparable ((· ≠ ·) : alternatingGroup (Fin n) → alternatingGroup (Fin n) → Prop) :=
  fun h => Relations.Ne.not_incomparable (S := alternatingGroup (Fin 4)) (h 4)

theorem trichotomous :
    ¬ ∀ (n : ℕ) [Fact (2 ≤ n)], Endorelation.Trichotomous ((· ≠ ·) : alternatingGroup (Fin n) → alternatingGroup (Fin n) → Prop) :=
  fun h => Relations.Ne.not_trichotomous (S := alternatingGroup (Fin 4)) (h 4)

theorem ferrers :
    ¬ ∀ (n : ℕ) [Fact (2 ≤ n)], Endorelation.Ferrers ((· ≠ ·) : alternatingGroup (Fin n) → alternatingGroup (Fin n) → Prop) :=
  fun h => Relations.Ne.not_ferrers (S := alternatingGroup (Fin 4)) (h 4)

theorem semitransitive :
    ¬ ∀ (n : ℕ) [Fact (2 ≤ n)], Endorelation.Semitransitive ((· ≠ ·) : alternatingGroup (Fin n) → alternatingGroup (Fin n) → Prop) :=
  fun h => Relations.Ne.not_semitransitive (S := alternatingGroup (Fin 4)) (h 4)

theorem has_increasing_pair :
    ∀ (n : ℕ) [Fact (2 ≤ n)], ¬ Endorelation.HasIncreasingPair ((· ≠ ·) : alternatingGroup (Fin n) → alternatingGroup (Fin n) → Prop) :=
  fun n _ => Relations.Ne.not_has_increasing_pair

theorem has_least :
    ∀ (n : ℕ) [Fact (2 ≤ n)], ¬ Endorelation.HasLeast ((· ≠ ·) : alternatingGroup (Fin n) → alternatingGroup (Fin n) → Prop) :=
  fun n _ => Relations.Ne.not_has_least

theorem has_greatest :
    ∀ (n : ℕ) [Fact (2 ≤ n)], ¬ Endorelation.HasGreatest ((· ≠ ·) : alternatingGroup (Fin n) → alternatingGroup (Fin n) → Prop) :=
  fun n _ => Relations.Ne.not_has_greatest

theorem subsets_have_least :
    ∀ (n : ℕ) [Fact (2 ≤ n)], ¬ Endorelation.SubsetsHaveLeast ((· ≠ ·) : alternatingGroup (Fin n) → alternatingGroup (Fin n) → Prop) :=
  fun n _ => Relations.Ne.not_subsets_have_least

theorem set_like :
    ∀ (n : ℕ) [Fact (2 ≤ n)], Endorelation.SetLike ((· ≠ ·) : alternatingGroup (Fin n) → alternatingGroup (Fin n) → Prop) :=
  fun n _ => Endorelation.setLike _

theorem many_to_many :
    ¬ ∀ (n : ℕ) [Fact (2 ≤ n)], Endorelation.ManyToMany ((· ≠ ·) : alternatingGroup (Fin n) → alternatingGroup (Fin n) → Prop) :=
  fun h => Relations.Ne.not_many_to_many_of_one (S := alternatingGroup (Fin 2)) (h 2)

theorem locally_finite :
    ∀ (n : ℕ) [Fact (2 ≤ n)], Endorelation.LocallyFinite ((· ≠ ·) : alternatingGroup (Fin n) → alternatingGroup (Fin n) → Prop) :=
  fun n _ => Between.finite

end endorelation.alternating.ne
