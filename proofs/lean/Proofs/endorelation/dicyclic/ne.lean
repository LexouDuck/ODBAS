import Mathlib.GroupTheory.SpecificGroups.Quaternion
import Odbas.Between
import Odbas.Relations
import Odbas.Sizes

/-! (Q₄ₙ, ≠) -/

namespace endorelation.dicyclic.ne
open Odbas

theorem universal :
    ∀ (n : ℕ) [Fact (2 ≤ n)], ¬ Endorelation.Universal ((· ≠ ·) : QuaternionGroup n → QuaternionGroup n → Prop) :=
  fun n _ => Relations.Ne.not_universal

theorem empty :
    ∀ (n : ℕ) [Fact (2 ≤ n)], ¬ Endorelation.Empty ((· ≠ ·) : QuaternionGroup n → QuaternionGroup n → Prop) :=
  fun n _ => Relations.Ne.not_empty

theorem identity :
    ∀ (n : ℕ) [Fact (2 ≤ n)], ¬ Endorelation.Identity ((· ≠ ·) : QuaternionGroup n → QuaternionGroup n → Prop) :=
  fun n _ => Relations.Ne.not_identity

theorem anti_identity :
    ∀ (n : ℕ) [Fact (2 ≤ n)], Endorelation.AntiIdentity ((· ≠ ·) : QuaternionGroup n → QuaternionGroup n → Prop) :=
  fun n _ => Relations.Ne.anti_identity

theorem reflexive :
    ∀ (n : ℕ) [Fact (2 ≤ n)], ¬ Endorelation.Reflexive ((· ≠ ·) : QuaternionGroup n → QuaternionGroup n → Prop) :=
  fun n _ => Relations.Ne.not_reflexive

theorem anti_reflexive :
    ∀ (n : ℕ) [Fact (2 ≤ n)], Endorelation.AntiReflexive ((· ≠ ·) : QuaternionGroup n → QuaternionGroup n → Prop) :=
  fun n _ => Relations.Ne.anti_reflexive

theorem coreflexive :
    ∀ (n : ℕ) [Fact (2 ≤ n)], ¬ Endorelation.Coreflexive ((· ≠ ·) : QuaternionGroup n → QuaternionGroup n → Prop) :=
  fun n _ => Relations.Ne.not_coreflexive

theorem anti_coreflexive :
    ∀ (n : ℕ) [Fact (2 ≤ n)], Endorelation.AntiCoreflexive ((· ≠ ·) : QuaternionGroup n → QuaternionGroup n → Prop) :=
  fun n _ => Relations.Ne.anti_coreflexive

theorem left_quasi_reflexive :
    ∀ (n : ℕ) [Fact (2 ≤ n)], ¬ Endorelation.LeftQuasiReflexive ((· ≠ ·) : QuaternionGroup n → QuaternionGroup n → Prop) :=
  fun n _ => Relations.Ne.not_left_quasi_reflexive

theorem right_quasi_reflexive :
    ∀ (n : ℕ) [Fact (2 ≤ n)], ¬ Endorelation.RightQuasiReflexive ((· ≠ ·) : QuaternionGroup n → QuaternionGroup n → Prop) :=
  fun n _ => Relations.Ne.not_right_quasi_reflexive

theorem symmetric :
    ∀ (n : ℕ) [Fact (2 ≤ n)], Endorelation.Symmetric ((· ≠ ·) : QuaternionGroup n → QuaternionGroup n → Prop) :=
  fun n _ => Relations.Ne.symmetric

theorem asymmetric :
    ∀ (n : ℕ) [Fact (2 ≤ n)], ¬ Endorelation.Asymmetric ((· ≠ ·) : QuaternionGroup n → QuaternionGroup n → Prop) :=
  fun n _ => Relations.Ne.not_asymmetric

theorem anti_symmetric :
    ∀ (n : ℕ) [Fact (2 ≤ n)], ¬ Endorelation.AntiSymmetric ((· ≠ ·) : QuaternionGroup n → QuaternionGroup n → Prop) :=
  fun n _ => Relations.Ne.not_anti_symmetric

theorem anti_asymmetric :
    ∀ (n : ℕ) [Fact (2 ≤ n)], Endorelation.AntiAsymmetric ((· ≠ ·) : QuaternionGroup n → QuaternionGroup n → Prop) :=
  fun n _ => Relations.Ne.anti_asymmetric

theorem transitive :
    ∀ (n : ℕ) [Fact (2 ≤ n)], ¬ Endorelation.Transitive ((· ≠ ·) : QuaternionGroup n → QuaternionGroup n → Prop) :=
  fun n _ => Relations.Ne.not_transitive

theorem anti_transitive :
    ∀ (n : ℕ) [Fact (2 ≤ n)], ¬ Endorelation.AntiTransitive ((· ≠ ·) : QuaternionGroup n → QuaternionGroup n → Prop) :=
  fun n _ => Relations.Ne.not_anti_transitive

theorem cotransitive :
    ∀ (n : ℕ) [Fact (2 ≤ n)], Endorelation.Cotransitive ((· ≠ ·) : QuaternionGroup n → QuaternionGroup n → Prop) :=
  fun n _ => Relations.Ne.cotransitive

theorem quasi_transitive :
    ∀ (n : ℕ) [Fact (2 ≤ n)], Endorelation.QuasiTransitive ((· ≠ ·) : QuaternionGroup n → QuaternionGroup n → Prop) :=
  fun n _ => Relations.Ne.quasi_transitive

theorem transitivity_of_incomparability :
    ∀ (n : ℕ) [Fact (2 ≤ n)], Endorelation.TransitivityOfIncomparability ((· ≠ ·) : QuaternionGroup n → QuaternionGroup n → Prop) :=
  fun n _ => Relations.Ne.transitivity_of_incomparability

theorem well_founded :
    ∀ (n : ℕ) [Fact (2 ≤ n)], ¬ Endorelation.WellFounded ((· ≠ ·) : QuaternionGroup n → QuaternionGroup n → Prop) :=
  fun n _ => Relations.Ne.not_well_founded

theorem left_total :
    ∀ (n : ℕ) [Fact (2 ≤ n)], Endorelation.LeftTotal ((· ≠ ·) : QuaternionGroup n → QuaternionGroup n → Prop) :=
  fun n _ => Relations.Ne.left_total

theorem right_total :
    ∀ (n : ℕ) [Fact (2 ≤ n)], Endorelation.RightTotal ((· ≠ ·) : QuaternionGroup n → QuaternionGroup n → Prop) :=
  fun n _ => Relations.Ne.right_total

theorem left_unique :
    ∀ (n : ℕ) [Fact (2 ≤ n)], ¬ Endorelation.LeftUnique ((· ≠ ·) : QuaternionGroup n → QuaternionGroup n → Prop) :=
  fun n _ => Relations.Ne.not_left_unique

theorem right_unique :
    ∀ (n : ℕ) [Fact (2 ≤ n)], ¬ Endorelation.RightUnique ((· ≠ ·) : QuaternionGroup n → QuaternionGroup n → Prop) :=
  fun n _ => Relations.Ne.not_right_unique

theorem left_euclidean :
    ∀ (n : ℕ) [Fact (2 ≤ n)], ¬ Endorelation.LeftEuclidean ((· ≠ ·) : QuaternionGroup n → QuaternionGroup n → Prop) :=
  fun n _ => Relations.Ne.not_left_euclidean

theorem right_euclidean :
    ∀ (n : ℕ) [Fact (2 ≤ n)], ¬ Endorelation.RightEuclidean ((· ≠ ·) : QuaternionGroup n → QuaternionGroup n → Prop) :=
  fun n _ => Relations.Ne.not_right_euclidean

theorem downward_directed :
    ∀ (n : ℕ) [Fact (2 ≤ n)], Endorelation.DownwardDirected ((· ≠ ·) : QuaternionGroup n → QuaternionGroup n → Prop) :=
  fun n _ => Relations.Ne.downward_directed

theorem upward_directed :
    ∀ (n : ℕ) [Fact (2 ≤ n)], Endorelation.UpwardDirected ((· ≠ ·) : QuaternionGroup n → QuaternionGroup n → Prop) :=
  fun n _ => Relations.Ne.upward_directed

theorem difunctional :
    ∀ (n : ℕ) [Fact (2 ≤ n)], ¬ Endorelation.Difunctional ((· ≠ ·) : QuaternionGroup n → QuaternionGroup n → Prop) :=
  fun n _ => Relations.Ne.not_difunctional

theorem dense :
    ∀ (n : ℕ) [Fact (2 ≤ n)], Endorelation.Dense ((· ≠ ·) : QuaternionGroup n → QuaternionGroup n → Prop) :=
  fun n _ => Relations.Ne.dense

theorem complete :
    ∀ (n : ℕ) [Fact (2 ≤ n)], Endorelation.Complete ((· ≠ ·) : QuaternionGroup n → QuaternionGroup n → Prop) :=
  fun n _ => Relations.Ne.complete

theorem comparable :
    ∀ (n : ℕ) [Fact (2 ≤ n)], ¬ Endorelation.Comparable ((· ≠ ·) : QuaternionGroup n → QuaternionGroup n → Prop) :=
  fun n _ => Relations.Ne.not_comparable

theorem incomparable :
    ∀ (n : ℕ) [Fact (2 ≤ n)], ¬ Endorelation.Incomparable ((· ≠ ·) : QuaternionGroup n → QuaternionGroup n → Prop) :=
  fun n _ => Relations.Ne.not_incomparable

theorem trichotomous :
    ∀ (n : ℕ) [Fact (2 ≤ n)], ¬ Endorelation.Trichotomous ((· ≠ ·) : QuaternionGroup n → QuaternionGroup n → Prop) :=
  fun n _ => Relations.Ne.not_trichotomous

theorem ferrers :
    ∀ (n : ℕ) [Fact (2 ≤ n)], ¬ Endorelation.Ferrers ((· ≠ ·) : QuaternionGroup n → QuaternionGroup n → Prop) :=
  fun n _ => Relations.Ne.not_ferrers

theorem semitransitive :
    ∀ (n : ℕ) [Fact (2 ≤ n)], ¬ Endorelation.Semitransitive ((· ≠ ·) : QuaternionGroup n → QuaternionGroup n → Prop) :=
  fun n _ => Relations.Ne.not_semitransitive

theorem has_increasing_pair :
    ∀ (n : ℕ) [Fact (2 ≤ n)], ¬ Endorelation.HasIncreasingPair ((· ≠ ·) : QuaternionGroup n → QuaternionGroup n → Prop) :=
  fun n _ => Relations.Ne.not_has_increasing_pair

theorem has_least :
    ∀ (n : ℕ) [Fact (2 ≤ n)], ¬ Endorelation.HasLeast ((· ≠ ·) : QuaternionGroup n → QuaternionGroup n → Prop) :=
  fun n _ => Relations.Ne.not_has_least

theorem has_greatest :
    ∀ (n : ℕ) [Fact (2 ≤ n)], ¬ Endorelation.HasGreatest ((· ≠ ·) : QuaternionGroup n → QuaternionGroup n → Prop) :=
  fun n _ => Relations.Ne.not_has_greatest

theorem subsets_have_least :
    ∀ (n : ℕ) [Fact (2 ≤ n)], ¬ Endorelation.SubsetsHaveLeast ((· ≠ ·) : QuaternionGroup n → QuaternionGroup n → Prop) :=
  fun n _ => Relations.Ne.not_subsets_have_least

theorem set_like :
    ∀ (n : ℕ) [Fact (2 ≤ n)], Endorelation.SetLike ((· ≠ ·) : QuaternionGroup n → QuaternionGroup n → Prop) :=
  fun n _ => Endorelation.setLike _

theorem many_to_many :
    ∀ (n : ℕ) [Fact (2 ≤ n)], Endorelation.ManyToMany ((· ≠ ·) : QuaternionGroup n → QuaternionGroup n → Prop) :=
  fun n _ => Relations.Ne.many_to_many

theorem locally_finite :
    ∀ (n : ℕ) [Fact (2 ≤ n)], Endorelation.LocallyFinite ((· ≠ ·) : QuaternionGroup n → QuaternionGroup n → Prop) :=
  fun n _ => Between.finite

end endorelation.dicyclic.ne
