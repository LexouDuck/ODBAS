import Mathlib.Data.Fintype.EquivFin
import Odbas.Between
import Odbas.Relations
import Odbas.Sizes
import Odbas.Strings

/-! (Σ_∞*, ≠) -/

namespace endorelation.string_inf.ne
open Odbas

theorem universal :
    ∀ (A : Type) [Infinite A], ¬ Endorelation.Universal ((· ≠ ·) : List A → List A → Prop) :=
  fun A _ => Relations.Ne.not_universal

theorem empty :
    ∀ (A : Type) [Infinite A], ¬ Endorelation.Empty ((· ≠ ·) : List A → List A → Prop) :=
  fun A _ => Relations.Ne.not_empty

theorem identity :
    ∀ (A : Type) [Infinite A], ¬ Endorelation.Identity ((· ≠ ·) : List A → List A → Prop) :=
  fun A _ => Relations.Ne.not_identity

theorem anti_identity :
    ∀ (A : Type) [Infinite A], Endorelation.AntiIdentity ((· ≠ ·) : List A → List A → Prop) :=
  fun A _ => Relations.Ne.anti_identity

theorem reflexive :
    ∀ (A : Type) [Infinite A], ¬ Endorelation.Reflexive ((· ≠ ·) : List A → List A → Prop) :=
  fun A _ => Relations.Ne.not_reflexive

theorem anti_reflexive :
    ∀ (A : Type) [Infinite A], Endorelation.AntiReflexive ((· ≠ ·) : List A → List A → Prop) :=
  fun A _ => Relations.Ne.anti_reflexive

theorem coreflexive :
    ∀ (A : Type) [Infinite A], ¬ Endorelation.Coreflexive ((· ≠ ·) : List A → List A → Prop) :=
  fun A _ => Relations.Ne.not_coreflexive

theorem anti_coreflexive :
    ∀ (A : Type) [Infinite A], Endorelation.AntiCoreflexive ((· ≠ ·) : List A → List A → Prop) :=
  fun A _ => Relations.Ne.anti_coreflexive

theorem left_quasi_reflexive :
    ∀ (A : Type) [Infinite A], ¬ Endorelation.LeftQuasiReflexive ((· ≠ ·) : List A → List A → Prop) :=
  fun A _ => Relations.Ne.not_left_quasi_reflexive

theorem right_quasi_reflexive :
    ∀ (A : Type) [Infinite A], ¬ Endorelation.RightQuasiReflexive ((· ≠ ·) : List A → List A → Prop) :=
  fun A _ => Relations.Ne.not_right_quasi_reflexive

theorem symmetric :
    ∀ (A : Type) [Infinite A], Endorelation.Symmetric ((· ≠ ·) : List A → List A → Prop) :=
  fun A _ => Relations.Ne.symmetric

theorem asymmetric :
    ∀ (A : Type) [Infinite A], ¬ Endorelation.Asymmetric ((· ≠ ·) : List A → List A → Prop) :=
  fun A _ => Relations.Ne.not_asymmetric

theorem anti_symmetric :
    ∀ (A : Type) [Infinite A], ¬ Endorelation.AntiSymmetric ((· ≠ ·) : List A → List A → Prop) :=
  fun A _ => Relations.Ne.not_anti_symmetric

theorem anti_asymmetric :
    ∀ (A : Type) [Infinite A], Endorelation.AntiAsymmetric ((· ≠ ·) : List A → List A → Prop) :=
  fun A _ => Relations.Ne.anti_asymmetric

theorem transitive :
    ∀ (A : Type) [Infinite A], ¬ Endorelation.Transitive ((· ≠ ·) : List A → List A → Prop) :=
  fun A _ => Relations.Ne.not_transitive

theorem anti_transitive :
    ∀ (A : Type) [Infinite A], ¬ Endorelation.AntiTransitive ((· ≠ ·) : List A → List A → Prop) :=
  fun A _ => Relations.Ne.not_anti_transitive

theorem cotransitive :
    ∀ (A : Type) [Infinite A], Endorelation.Cotransitive ((· ≠ ·) : List A → List A → Prop) :=
  fun A _ => Relations.Ne.cotransitive

theorem quasi_transitive :
    ∀ (A : Type) [Infinite A], Endorelation.QuasiTransitive ((· ≠ ·) : List A → List A → Prop) :=
  fun A _ => Relations.Ne.quasi_transitive

theorem transitivity_of_incomparability :
    ∀ (A : Type) [Infinite A], Endorelation.TransitivityOfIncomparability ((· ≠ ·) : List A → List A → Prop) :=
  fun A _ => Relations.Ne.transitivity_of_incomparability

theorem well_founded :
    ∀ (A : Type) [Infinite A], ¬ Endorelation.WellFounded ((· ≠ ·) : List A → List A → Prop) :=
  fun A _ => Relations.Ne.not_well_founded

theorem left_total :
    ∀ (A : Type) [Infinite A], Endorelation.LeftTotal ((· ≠ ·) : List A → List A → Prop) :=
  fun A _ => Relations.Ne.left_total

theorem right_total :
    ∀ (A : Type) [Infinite A], Endorelation.RightTotal ((· ≠ ·) : List A → List A → Prop) :=
  fun A _ => Relations.Ne.right_total

theorem left_unique :
    ∀ (A : Type) [Infinite A], ¬ Endorelation.LeftUnique ((· ≠ ·) : List A → List A → Prop) :=
  fun A _ => Relations.Ne.not_left_unique

theorem right_unique :
    ∀ (A : Type) [Infinite A], ¬ Endorelation.RightUnique ((· ≠ ·) : List A → List A → Prop) :=
  fun A _ => Relations.Ne.not_right_unique

theorem left_euclidean :
    ∀ (A : Type) [Infinite A], ¬ Endorelation.LeftEuclidean ((· ≠ ·) : List A → List A → Prop) :=
  fun A _ => Relations.Ne.not_left_euclidean

theorem right_euclidean :
    ∀ (A : Type) [Infinite A], ¬ Endorelation.RightEuclidean ((· ≠ ·) : List A → List A → Prop) :=
  fun A _ => Relations.Ne.not_right_euclidean

theorem downward_directed :
    ∀ (A : Type) [Infinite A], Endorelation.DownwardDirected ((· ≠ ·) : List A → List A → Prop) :=
  fun A _ => Relations.Ne.downward_directed

theorem upward_directed :
    ∀ (A : Type) [Infinite A], Endorelation.UpwardDirected ((· ≠ ·) : List A → List A → Prop) :=
  fun A _ => Relations.Ne.upward_directed

theorem difunctional :
    ∀ (A : Type) [Infinite A], ¬ Endorelation.Difunctional ((· ≠ ·) : List A → List A → Prop) :=
  fun A _ => Relations.Ne.not_difunctional

theorem dense : ∀ (A : Type) [Infinite A], Endorelation.Dense ((· ≠ ·) : List A → List A → Prop) :=
  fun A _ => Relations.Ne.dense

theorem complete :
    ∀ (A : Type) [Infinite A], Endorelation.Complete ((· ≠ ·) : List A → List A → Prop) :=
  fun A _ => Relations.Ne.complete

theorem comparable :
    ∀ (A : Type) [Infinite A], ¬ Endorelation.Comparable ((· ≠ ·) : List A → List A → Prop) :=
  fun A _ => Relations.Ne.not_comparable

theorem incomparable :
    ∀ (A : Type) [Infinite A], ¬ Endorelation.Incomparable ((· ≠ ·) : List A → List A → Prop) :=
  fun A _ => Relations.Ne.not_incomparable

theorem trichotomous :
    ∀ (A : Type) [Infinite A], ¬ Endorelation.Trichotomous ((· ≠ ·) : List A → List A → Prop) :=
  fun A _ => Relations.Ne.not_trichotomous

theorem ferrers :
    ∀ (A : Type) [Infinite A], ¬ Endorelation.Ferrers ((· ≠ ·) : List A → List A → Prop) :=
  fun A _ => Relations.Ne.not_ferrers

theorem semitransitive :
    ∀ (A : Type) [Infinite A], ¬ Endorelation.Semitransitive ((· ≠ ·) : List A → List A → Prop) :=
  fun A _ => Relations.Ne.not_semitransitive

theorem has_increasing_pair :
    ∀ (A : Type) [Infinite A], ¬ Endorelation.HasIncreasingPair ((· ≠ ·) : List A → List A → Prop) :=
  fun A _ => Relations.Ne.not_has_increasing_pair

theorem has_least :
    ∀ (A : Type) [Infinite A], ¬ Endorelation.HasLeast ((· ≠ ·) : List A → List A → Prop) :=
  fun A _ => Relations.Ne.not_has_least

theorem has_greatest :
    ∀ (A : Type) [Infinite A], ¬ Endorelation.HasGreatest ((· ≠ ·) : List A → List A → Prop) :=
  fun A _ => Relations.Ne.not_has_greatest

theorem subsets_have_least :
    ∀ (A : Type) [Infinite A], ¬ Endorelation.SubsetsHaveLeast ((· ≠ ·) : List A → List A → Prop) :=
  fun A _ => Relations.Ne.not_subsets_have_least

theorem set_like :
    ∀ (A : Type) [Infinite A], Endorelation.SetLike ((· ≠ ·) : List A → List A → Prop) :=
  fun A _ => Endorelation.setLike _

theorem many_to_many :
    ∀ (A : Type) [Infinite A], Endorelation.ManyToMany ((· ≠ ·) : List A → List A → Prop) :=
  fun A _ => Relations.Ne.many_to_many

theorem locally_finite :
    ∀ (A : Type) [Infinite A], ¬ Endorelation.LocallyFinite ((· ≠ ·) : List A → List A → Prop) :=
  fun A _ => Between.ne

end endorelation.string_inf.ne
