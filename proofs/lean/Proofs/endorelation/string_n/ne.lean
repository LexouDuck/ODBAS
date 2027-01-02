import Odbas.Between
import Odbas.Relations
import Odbas.Sizes
import Odbas.Strings

/-! (Σₙ*, ≠) -/

namespace endorelation.string_n.ne
open Odbas

theorem universal :
    ∀ (n : ℕ) [NeZero n], ¬ Endorelation.Universal ((· ≠ ·) : List (Fin n) → List (Fin n) → Prop) :=
  fun n _ => Relations.Ne.not_universal

theorem empty :
    ∀ (n : ℕ) [NeZero n], ¬ Endorelation.Empty ((· ≠ ·) : List (Fin n) → List (Fin n) → Prop) :=
  fun n _ => Relations.Ne.not_empty

theorem identity :
    ∀ (n : ℕ) [NeZero n], ¬ Endorelation.Identity ((· ≠ ·) : List (Fin n) → List (Fin n) → Prop) :=
  fun n _ => Relations.Ne.not_identity

theorem anti_identity :
    ∀ (n : ℕ) [NeZero n], Endorelation.AntiIdentity ((· ≠ ·) : List (Fin n) → List (Fin n) → Prop) :=
  fun n _ => Relations.Ne.anti_identity

theorem reflexive :
    ∀ (n : ℕ) [NeZero n], ¬ Endorelation.Reflexive ((· ≠ ·) : List (Fin n) → List (Fin n) → Prop) :=
  fun n _ => Relations.Ne.not_reflexive

theorem anti_reflexive :
    ∀ (n : ℕ) [NeZero n], Endorelation.AntiReflexive ((· ≠ ·) : List (Fin n) → List (Fin n) → Prop) :=
  fun n _ => Relations.Ne.anti_reflexive

theorem coreflexive :
    ∀ (n : ℕ) [NeZero n], ¬ Endorelation.Coreflexive ((· ≠ ·) : List (Fin n) → List (Fin n) → Prop) :=
  fun n _ => Relations.Ne.not_coreflexive

theorem anti_coreflexive :
    ∀ (n : ℕ) [NeZero n], Endorelation.AntiCoreflexive ((· ≠ ·) : List (Fin n) → List (Fin n) → Prop) :=
  fun n _ => Relations.Ne.anti_coreflexive

theorem left_quasi_reflexive :
    ∀ (n : ℕ) [NeZero n], ¬ Endorelation.LeftQuasiReflexive ((· ≠ ·) : List (Fin n) → List (Fin n) → Prop) :=
  fun n _ => Relations.Ne.not_left_quasi_reflexive

theorem right_quasi_reflexive :
    ∀ (n : ℕ) [NeZero n], ¬ Endorelation.RightQuasiReflexive ((· ≠ ·) : List (Fin n) → List (Fin n) → Prop) :=
  fun n _ => Relations.Ne.not_right_quasi_reflexive

theorem symmetric :
    ∀ (n : ℕ) [NeZero n], Endorelation.Symmetric ((· ≠ ·) : List (Fin n) → List (Fin n) → Prop) :=
  fun n _ => Relations.Ne.symmetric

theorem asymmetric :
    ∀ (n : ℕ) [NeZero n], ¬ Endorelation.Asymmetric ((· ≠ ·) : List (Fin n) → List (Fin n) → Prop) :=
  fun n _ => Relations.Ne.not_asymmetric

theorem anti_symmetric :
    ∀ (n : ℕ) [NeZero n], ¬ Endorelation.AntiSymmetric ((· ≠ ·) : List (Fin n) → List (Fin n) → Prop) :=
  fun n _ => Relations.Ne.not_anti_symmetric

theorem anti_asymmetric :
    ∀ (n : ℕ) [NeZero n], Endorelation.AntiAsymmetric ((· ≠ ·) : List (Fin n) → List (Fin n) → Prop) :=
  fun n _ => Relations.Ne.anti_asymmetric

theorem transitive :
    ∀ (n : ℕ) [NeZero n], ¬ Endorelation.Transitive ((· ≠ ·) : List (Fin n) → List (Fin n) → Prop) :=
  fun n _ => Relations.Ne.not_transitive

theorem anti_transitive :
    ∀ (n : ℕ) [NeZero n], ¬ Endorelation.AntiTransitive ((· ≠ ·) : List (Fin n) → List (Fin n) → Prop) :=
  fun n _ => Relations.Ne.not_anti_transitive

theorem cotransitive :
    ∀ (n : ℕ) [NeZero n], Endorelation.Cotransitive ((· ≠ ·) : List (Fin n) → List (Fin n) → Prop) :=
  fun n _ => Relations.Ne.cotransitive

theorem quasi_transitive :
    ∀ (n : ℕ) [NeZero n], Endorelation.QuasiTransitive ((· ≠ ·) : List (Fin n) → List (Fin n) → Prop) :=
  fun n _ => Relations.Ne.quasi_transitive

theorem transitivity_of_incomparability :
    ∀ (n : ℕ) [NeZero n], Endorelation.TransitivityOfIncomparability ((· ≠ ·) : List (Fin n) → List (Fin n) → Prop) :=
  fun n _ => Relations.Ne.transitivity_of_incomparability

theorem well_founded :
    ∀ (n : ℕ) [NeZero n], ¬ Endorelation.WellFounded ((· ≠ ·) : List (Fin n) → List (Fin n) → Prop) :=
  fun n _ => Relations.Ne.not_well_founded

theorem left_total :
    ∀ (n : ℕ) [NeZero n], Endorelation.LeftTotal ((· ≠ ·) : List (Fin n) → List (Fin n) → Prop) :=
  fun n _ => Relations.Ne.left_total

theorem right_total :
    ∀ (n : ℕ) [NeZero n], Endorelation.RightTotal ((· ≠ ·) : List (Fin n) → List (Fin n) → Prop) :=
  fun n _ => Relations.Ne.right_total

theorem left_unique :
    ∀ (n : ℕ) [NeZero n], ¬ Endorelation.LeftUnique ((· ≠ ·) : List (Fin n) → List (Fin n) → Prop) :=
  fun n _ => Relations.Ne.not_left_unique

theorem right_unique :
    ∀ (n : ℕ) [NeZero n], ¬ Endorelation.RightUnique ((· ≠ ·) : List (Fin n) → List (Fin n) → Prop) :=
  fun n _ => Relations.Ne.not_right_unique

theorem left_euclidean :
    ∀ (n : ℕ) [NeZero n], ¬ Endorelation.LeftEuclidean ((· ≠ ·) : List (Fin n) → List (Fin n) → Prop) :=
  fun n _ => Relations.Ne.not_left_euclidean

theorem right_euclidean :
    ∀ (n : ℕ) [NeZero n], ¬ Endorelation.RightEuclidean ((· ≠ ·) : List (Fin n) → List (Fin n) → Prop) :=
  fun n _ => Relations.Ne.not_right_euclidean

theorem downward_directed :
    ∀ (n : ℕ) [NeZero n], Endorelation.DownwardDirected ((· ≠ ·) : List (Fin n) → List (Fin n) → Prop) :=
  fun n _ => Relations.Ne.downward_directed

theorem upward_directed :
    ∀ (n : ℕ) [NeZero n], Endorelation.UpwardDirected ((· ≠ ·) : List (Fin n) → List (Fin n) → Prop) :=
  fun n _ => Relations.Ne.upward_directed

theorem difunctional :
    ∀ (n : ℕ) [NeZero n], ¬ Endorelation.Difunctional ((· ≠ ·) : List (Fin n) → List (Fin n) → Prop) :=
  fun n _ => Relations.Ne.not_difunctional

theorem dense :
    ∀ (n : ℕ) [NeZero n], Endorelation.Dense ((· ≠ ·) : List (Fin n) → List (Fin n) → Prop) :=
  fun n _ => Relations.Ne.dense

theorem complete :
    ∀ (n : ℕ) [NeZero n], Endorelation.Complete ((· ≠ ·) : List (Fin n) → List (Fin n) → Prop) :=
  fun n _ => Relations.Ne.complete

theorem comparable :
    ∀ (n : ℕ) [NeZero n], ¬ Endorelation.Comparable ((· ≠ ·) : List (Fin n) → List (Fin n) → Prop) :=
  fun n _ => Relations.Ne.not_comparable

theorem incomparable :
    ∀ (n : ℕ) [NeZero n], ¬ Endorelation.Incomparable ((· ≠ ·) : List (Fin n) → List (Fin n) → Prop) :=
  fun n _ => Relations.Ne.not_incomparable

theorem trichotomous :
    ∀ (n : ℕ) [NeZero n], ¬ Endorelation.Trichotomous ((· ≠ ·) : List (Fin n) → List (Fin n) → Prop) :=
  fun n _ => Relations.Ne.not_trichotomous

theorem ferrers :
    ∀ (n : ℕ) [NeZero n], ¬ Endorelation.Ferrers ((· ≠ ·) : List (Fin n) → List (Fin n) → Prop) :=
  fun n _ => Relations.Ne.not_ferrers

theorem semitransitive :
    ∀ (n : ℕ) [NeZero n], ¬ Endorelation.Semitransitive ((· ≠ ·) : List (Fin n) → List (Fin n) → Prop) :=
  fun n _ => Relations.Ne.not_semitransitive

theorem has_increasing_pair :
    ∀ (n : ℕ) [NeZero n], ¬ Endorelation.HasIncreasingPair ((· ≠ ·) : List (Fin n) → List (Fin n) → Prop) :=
  fun n _ => Relations.Ne.not_has_increasing_pair

theorem has_least :
    ∀ (n : ℕ) [NeZero n], ¬ Endorelation.HasLeast ((· ≠ ·) : List (Fin n) → List (Fin n) → Prop) :=
  fun n _ => Relations.Ne.not_has_least

theorem has_greatest :
    ∀ (n : ℕ) [NeZero n], ¬ Endorelation.HasGreatest ((· ≠ ·) : List (Fin n) → List (Fin n) → Prop) :=
  fun n _ => Relations.Ne.not_has_greatest

theorem subsets_have_least :
    ∀ (n : ℕ) [NeZero n], ¬ Endorelation.SubsetsHaveLeast ((· ≠ ·) : List (Fin n) → List (Fin n) → Prop) :=
  fun n _ => Relations.Ne.not_subsets_have_least

theorem set_like :
    ∀ (n : ℕ) [NeZero n], Endorelation.SetLike ((· ≠ ·) : List (Fin n) → List (Fin n) → Prop) :=
  fun n _ => Endorelation.setLike _

theorem many_to_many :
    ∀ (n : ℕ) [NeZero n], Endorelation.ManyToMany ((· ≠ ·) : List (Fin n) → List (Fin n) → Prop) :=
  fun n _ => Relations.Ne.many_to_many

theorem locally_finite :
    ∀ (n : ℕ) [NeZero n], ¬ Endorelation.LocallyFinite ((· ≠ ·) : List (Fin n) → List (Fin n) → Prop) :=
  fun n _ => Between.ne

end endorelation.string_n.ne
