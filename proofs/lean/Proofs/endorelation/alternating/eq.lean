import Mathlib.GroupTheory.SpecificGroups.Alternating
import Odbas.Relations
import Odbas.Sizes

/-! (Aₙ, =) -/

namespace endorelation.alternating.eq
open Odbas

private instance : Fact (2 ≤ 4) := ⟨by decide⟩
private instance : Fact (2 ≤ 2) := ⟨le_rfl⟩
private instance : Relations.Three (alternatingGroup (Fin 4)) := (Sizes.alternating 4).resolve_left fun h => by
  have := Fintype.card_le_one_iff_subsingleton.mpr h; revert this; decide

theorem universal :
    ¬ ∀ (n : ℕ) [Fact (2 ≤ n)], Endorelation.Universal ((· = ·) : alternatingGroup (Fin n) → alternatingGroup (Fin n) → Prop) :=
  fun h => Relations.Eq.not_universal (S := alternatingGroup (Fin 4)) (h 4)

theorem empty :
    ∀ (n : ℕ) [Fact (2 ≤ n)], ¬ Endorelation.Empty ((· = ·) : alternatingGroup (Fin n) → alternatingGroup (Fin n) → Prop) :=
  fun n _ => Relations.Eq.not_empty

theorem identity :
    ∀ (n : ℕ) [Fact (2 ≤ n)], Endorelation.Identity ((· = ·) : alternatingGroup (Fin n) → alternatingGroup (Fin n) → Prop) :=
  fun n _ => Relations.Eq.identity

theorem anti_identity :
    ∀ (n : ℕ) [Fact (2 ≤ n)], ¬ Endorelation.AntiIdentity ((· = ·) : alternatingGroup (Fin n) → alternatingGroup (Fin n) → Prop) :=
  fun n _ => Relations.Eq.not_anti_identity

theorem reflexive :
    ∀ (n : ℕ) [Fact (2 ≤ n)], Endorelation.Reflexive ((· = ·) : alternatingGroup (Fin n) → alternatingGroup (Fin n) → Prop) :=
  fun n _ => Relations.Eq.reflexive

theorem anti_reflexive :
    ∀ (n : ℕ) [Fact (2 ≤ n)], ¬ Endorelation.AntiReflexive ((· = ·) : alternatingGroup (Fin n) → alternatingGroup (Fin n) → Prop) :=
  fun n _ => Relations.Eq.not_anti_reflexive

theorem coreflexive :
    ∀ (n : ℕ) [Fact (2 ≤ n)], Endorelation.Coreflexive ((· = ·) : alternatingGroup (Fin n) → alternatingGroup (Fin n) → Prop) :=
  fun n _ => Relations.Eq.coreflexive

theorem anti_coreflexive :
    ∀ (n : ℕ) [Fact (2 ≤ n)], ¬ Endorelation.AntiCoreflexive ((· = ·) : alternatingGroup (Fin n) → alternatingGroup (Fin n) → Prop) :=
  fun n _ => Relations.Eq.not_anti_coreflexive

theorem left_quasi_reflexive :
    ∀ (n : ℕ) [Fact (2 ≤ n)], Endorelation.LeftQuasiReflexive ((· = ·) : alternatingGroup (Fin n) → alternatingGroup (Fin n) → Prop) :=
  fun n _ => Relations.Eq.left_quasi_reflexive

theorem right_quasi_reflexive :
    ∀ (n : ℕ) [Fact (2 ≤ n)], Endorelation.RightQuasiReflexive ((· = ·) : alternatingGroup (Fin n) → alternatingGroup (Fin n) → Prop) :=
  fun n _ => Relations.Eq.right_quasi_reflexive

theorem symmetric :
    ∀ (n : ℕ) [Fact (2 ≤ n)], Endorelation.Symmetric ((· = ·) : alternatingGroup (Fin n) → alternatingGroup (Fin n) → Prop) :=
  fun n _ => Relations.Eq.symmetric

theorem asymmetric :
    ∀ (n : ℕ) [Fact (2 ≤ n)], ¬ Endorelation.Asymmetric ((· = ·) : alternatingGroup (Fin n) → alternatingGroup (Fin n) → Prop) :=
  fun n _ => Relations.Eq.not_asymmetric

theorem anti_symmetric :
    ∀ (n : ℕ) [Fact (2 ≤ n)], Endorelation.AntiSymmetric ((· = ·) : alternatingGroup (Fin n) → alternatingGroup (Fin n) → Prop) :=
  fun n _ => Relations.Eq.anti_symmetric

theorem anti_asymmetric :
    ∀ (n : ℕ) [Fact (2 ≤ n)], ¬ Endorelation.AntiAsymmetric ((· = ·) : alternatingGroup (Fin n) → alternatingGroup (Fin n) → Prop) :=
  fun n _ => Relations.Eq.not_anti_asymmetric

theorem transitive :
    ∀ (n : ℕ) [Fact (2 ≤ n)], Endorelation.Transitive ((· = ·) : alternatingGroup (Fin n) → alternatingGroup (Fin n) → Prop) :=
  fun n _ => Relations.Eq.transitive

theorem anti_transitive :
    ∀ (n : ℕ) [Fact (2 ≤ n)], ¬ Endorelation.AntiTransitive ((· = ·) : alternatingGroup (Fin n) → alternatingGroup (Fin n) → Prop) :=
  fun n _ => Relations.Eq.not_anti_transitive

theorem cotransitive :
    ¬ ∀ (n : ℕ) [Fact (2 ≤ n)], Endorelation.Cotransitive ((· = ·) : alternatingGroup (Fin n) → alternatingGroup (Fin n) → Prop) :=
  fun h => Relations.Eq.not_cotransitive (S := alternatingGroup (Fin 4)) (h 4)

theorem quasi_transitive :
    ∀ (n : ℕ) [Fact (2 ≤ n)], Endorelation.QuasiTransitive ((· = ·) : alternatingGroup (Fin n) → alternatingGroup (Fin n) → Prop) :=
  fun n _ => Relations.Eq.quasi_transitive

theorem transitivity_of_incomparability :
    ¬ ∀ (n : ℕ) [Fact (2 ≤ n)], Endorelation.TransitivityOfIncomparability ((· = ·) : alternatingGroup (Fin n) → alternatingGroup (Fin n) → Prop) :=
  fun h => Relations.Eq.not_transitivity_of_incomparability (S := alternatingGroup (Fin 4)) (h 4)

theorem well_founded :
    ∀ (n : ℕ) [Fact (2 ≤ n)], ¬ Endorelation.WellFounded ((· = ·) : alternatingGroup (Fin n) → alternatingGroup (Fin n) → Prop) :=
  fun n _ => Relations.Eq.not_well_founded

theorem left_total :
    ∀ (n : ℕ) [Fact (2 ≤ n)], Endorelation.LeftTotal ((· = ·) : alternatingGroup (Fin n) → alternatingGroup (Fin n) → Prop) :=
  fun n _ => Relations.Eq.left_total

theorem right_total :
    ∀ (n : ℕ) [Fact (2 ≤ n)], Endorelation.RightTotal ((· = ·) : alternatingGroup (Fin n) → alternatingGroup (Fin n) → Prop) :=
  fun n _ => Relations.Eq.right_total

theorem left_unique :
    ∀ (n : ℕ) [Fact (2 ≤ n)], Endorelation.LeftUnique ((· = ·) : alternatingGroup (Fin n) → alternatingGroup (Fin n) → Prop) :=
  fun n _ => Relations.Eq.left_unique

theorem right_unique :
    ∀ (n : ℕ) [Fact (2 ≤ n)], Endorelation.RightUnique ((· = ·) : alternatingGroup (Fin n) → alternatingGroup (Fin n) → Prop) :=
  fun n _ => Relations.Eq.right_unique

theorem left_euclidean :
    ∀ (n : ℕ) [Fact (2 ≤ n)], Endorelation.LeftEuclidean ((· = ·) : alternatingGroup (Fin n) → alternatingGroup (Fin n) → Prop) :=
  fun n _ => Relations.Eq.left_euclidean

theorem right_euclidean :
    ∀ (n : ℕ) [Fact (2 ≤ n)], Endorelation.RightEuclidean ((· = ·) : alternatingGroup (Fin n) → alternatingGroup (Fin n) → Prop) :=
  fun n _ => Relations.Eq.right_euclidean

theorem downward_directed :
    ¬ ∀ (n : ℕ) [Fact (2 ≤ n)], Endorelation.DownwardDirected ((· = ·) : alternatingGroup (Fin n) → alternatingGroup (Fin n) → Prop) :=
  fun h => Relations.Eq.not_downward_directed (S := alternatingGroup (Fin 4)) (h 4)

theorem upward_directed :
    ¬ ∀ (n : ℕ) [Fact (2 ≤ n)], Endorelation.UpwardDirected ((· = ·) : alternatingGroup (Fin n) → alternatingGroup (Fin n) → Prop) :=
  fun h => Relations.Eq.not_upward_directed (S := alternatingGroup (Fin 4)) (h 4)

theorem difunctional :
    ∀ (n : ℕ) [Fact (2 ≤ n)], Endorelation.Difunctional ((· = ·) : alternatingGroup (Fin n) → alternatingGroup (Fin n) → Prop) :=
  fun n _ => Relations.Eq.difunctional

theorem dense :
    ∀ (n : ℕ) [Fact (2 ≤ n)], Endorelation.Dense ((· = ·) : alternatingGroup (Fin n) → alternatingGroup (Fin n) → Prop) :=
  fun n _ => Relations.Eq.dense

theorem complete :
    ¬ ∀ (n : ℕ) [Fact (2 ≤ n)], Endorelation.Complete ((· = ·) : alternatingGroup (Fin n) → alternatingGroup (Fin n) → Prop) :=
  fun h => Relations.Eq.not_complete (S := alternatingGroup (Fin 4)) (h 4)

theorem comparable :
    ¬ ∀ (n : ℕ) [Fact (2 ≤ n)], Endorelation.Comparable ((· = ·) : alternatingGroup (Fin n) → alternatingGroup (Fin n) → Prop) :=
  fun h => Relations.Eq.not_comparable (S := alternatingGroup (Fin 4)) (h 4)

theorem incomparable :
    ∀ (n : ℕ) [Fact (2 ≤ n)], ¬ Endorelation.Incomparable ((· = ·) : alternatingGroup (Fin n) → alternatingGroup (Fin n) → Prop) :=
  fun n _ => Relations.Eq.not_incomparable

theorem trichotomous :
    ∀ (n : ℕ) [Fact (2 ≤ n)], ¬ Endorelation.Trichotomous ((· = ·) : alternatingGroup (Fin n) → alternatingGroup (Fin n) → Prop) :=
  fun n _ => Relations.Eq.not_trichotomous

theorem ferrers :
    ¬ ∀ (n : ℕ) [Fact (2 ≤ n)], Endorelation.Ferrers ((· = ·) : alternatingGroup (Fin n) → alternatingGroup (Fin n) → Prop) :=
  fun h => Relations.Eq.not_ferrers (S := alternatingGroup (Fin 4)) (h 4)

theorem semitransitive :
    ¬ ∀ (n : ℕ) [Fact (2 ≤ n)], Endorelation.Semitransitive ((· = ·) : alternatingGroup (Fin n) → alternatingGroup (Fin n) → Prop) :=
  fun h => Relations.Eq.not_semitransitive (S := alternatingGroup (Fin 4)) (h 4)

theorem has_increasing_pair :
    ∀ (n : ℕ) [Fact (2 ≤ n)], Endorelation.HasIncreasingPair ((· = ·) : alternatingGroup (Fin n) → alternatingGroup (Fin n) → Prop) :=
  fun n _ => Relations.Eq.has_increasing_pair

theorem has_least :
    ¬ ∀ (n : ℕ) [Fact (2 ≤ n)], Endorelation.HasLeast ((· = ·) : alternatingGroup (Fin n) → alternatingGroup (Fin n) → Prop) :=
  fun h => Relations.Eq.not_has_least (S := alternatingGroup (Fin 4)) (h 4)

theorem has_greatest :
    ¬ ∀ (n : ℕ) [Fact (2 ≤ n)], Endorelation.HasGreatest ((· = ·) : alternatingGroup (Fin n) → alternatingGroup (Fin n) → Prop) :=
  fun h => Relations.Eq.not_has_greatest (S := alternatingGroup (Fin 4)) (h 4)

theorem subsets_have_least :
    ¬ ∀ (n : ℕ) [Fact (2 ≤ n)], Endorelation.SubsetsHaveLeast ((· = ·) : alternatingGroup (Fin n) → alternatingGroup (Fin n) → Prop) :=
  fun h => Relations.Eq.not_subsets_have_least (S := alternatingGroup (Fin 4)) (h 4)

theorem set_like :
    ∀ (n : ℕ) [Fact (2 ≤ n)], Endorelation.SetLike ((· = ·) : alternatingGroup (Fin n) → alternatingGroup (Fin n) → Prop) :=
  fun n _ => Endorelation.setLike _

end endorelation.alternating.eq
