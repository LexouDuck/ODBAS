import Mathlib.Basic.Real.Basic
import Odbas.Between
import Odbas.Relations
import Odbas.Sizes

/-! (ℝⁿ, ≠) -/

namespace endorelation.vector.ne
open Odbas

theorem universal :
    ∀ (n : ℕ) [NeZero n], ¬ Endorelation.Universal ((· ≠ ·) : (Fin n → ℝ) → (Fin n → ℝ) → Prop) :=
  fun n _ => Relations.Ne.not_universal

theorem empty :
    ∀ (n : ℕ) [NeZero n], ¬ Endorelation.Empty ((· ≠ ·) : (Fin n → ℝ) → (Fin n → ℝ) → Prop) :=
  fun n _ => Relations.Ne.not_empty

theorem identity :
    ∀ (n : ℕ) [NeZero n], ¬ Endorelation.Identity ((· ≠ ·) : (Fin n → ℝ) → (Fin n → ℝ) → Prop) :=
  fun n _ => Relations.Ne.not_identity

theorem anti_identity :
    ∀ (n : ℕ) [NeZero n], Endorelation.AntiIdentity ((· ≠ ·) : (Fin n → ℝ) → (Fin n → ℝ) → Prop) :=
  fun n _ => Relations.Ne.anti_identity

theorem reflexive :
    ∀ (n : ℕ) [NeZero n], ¬ Endorelation.Reflexive ((· ≠ ·) : (Fin n → ℝ) → (Fin n → ℝ) → Prop) :=
  fun n _ => Relations.Ne.not_reflexive

theorem anti_reflexive :
    ∀ (n : ℕ) [NeZero n], Endorelation.AntiReflexive ((· ≠ ·) : (Fin n → ℝ) → (Fin n → ℝ) → Prop) :=
  fun n _ => Relations.Ne.anti_reflexive

theorem coreflexive :
    ∀ (n : ℕ) [NeZero n], ¬ Endorelation.Coreflexive ((· ≠ ·) : (Fin n → ℝ) → (Fin n → ℝ) → Prop) :=
  fun n _ => Relations.Ne.not_coreflexive

theorem anti_coreflexive :
    ∀ (n : ℕ) [NeZero n], Endorelation.AntiCoreflexive ((· ≠ ·) : (Fin n → ℝ) → (Fin n → ℝ) → Prop) :=
  fun n _ => Relations.Ne.anti_coreflexive

theorem left_quasi_reflexive :
    ∀ (n : ℕ) [NeZero n], ¬ Endorelation.LeftQuasiReflexive ((· ≠ ·) : (Fin n → ℝ) → (Fin n → ℝ) → Prop) :=
  fun n _ => Relations.Ne.not_left_quasi_reflexive

theorem right_quasi_reflexive :
    ∀ (n : ℕ) [NeZero n], ¬ Endorelation.RightQuasiReflexive ((· ≠ ·) : (Fin n → ℝ) → (Fin n → ℝ) → Prop) :=
  fun n _ => Relations.Ne.not_right_quasi_reflexive

theorem symmetric :
    ∀ (n : ℕ) [NeZero n], Endorelation.Symmetric ((· ≠ ·) : (Fin n → ℝ) → (Fin n → ℝ) → Prop) :=
  fun n _ => Relations.Ne.symmetric

theorem asymmetric :
    ∀ (n : ℕ) [NeZero n], ¬ Endorelation.Asymmetric ((· ≠ ·) : (Fin n → ℝ) → (Fin n → ℝ) → Prop) :=
  fun n _ => Relations.Ne.not_asymmetric

theorem anti_symmetric :
    ∀ (n : ℕ) [NeZero n], ¬ Endorelation.AntiSymmetric ((· ≠ ·) : (Fin n → ℝ) → (Fin n → ℝ) → Prop) :=
  fun n _ => Relations.Ne.not_anti_symmetric

theorem anti_asymmetric :
    ∀ (n : ℕ) [NeZero n], Endorelation.AntiAsymmetric ((· ≠ ·) : (Fin n → ℝ) → (Fin n → ℝ) → Prop) :=
  fun n _ => Relations.Ne.anti_asymmetric

theorem transitive :
    ∀ (n : ℕ) [NeZero n], ¬ Endorelation.Transitive ((· ≠ ·) : (Fin n → ℝ) → (Fin n → ℝ) → Prop) :=
  fun n _ => Relations.Ne.not_transitive

theorem anti_transitive :
    ∀ (n : ℕ) [NeZero n], ¬ Endorelation.AntiTransitive ((· ≠ ·) : (Fin n → ℝ) → (Fin n → ℝ) → Prop) :=
  fun n _ => Relations.Ne.not_anti_transitive

theorem cotransitive :
    ∀ (n : ℕ) [NeZero n], Endorelation.Cotransitive ((· ≠ ·) : (Fin n → ℝ) → (Fin n → ℝ) → Prop) :=
  fun n _ => Relations.Ne.cotransitive

theorem quasi_transitive :
    ∀ (n : ℕ) [NeZero n], Endorelation.QuasiTransitive ((· ≠ ·) : (Fin n → ℝ) → (Fin n → ℝ) → Prop) :=
  fun n _ => Relations.Ne.quasi_transitive

theorem transitivity_of_incomparability :
    ∀ (n : ℕ) [NeZero n], Endorelation.TransitivityOfIncomparability ((· ≠ ·) : (Fin n → ℝ) → (Fin n → ℝ) → Prop) :=
  fun n _ => Relations.Ne.transitivity_of_incomparability

theorem well_founded :
    ∀ (n : ℕ) [NeZero n], ¬ Endorelation.WellFounded ((· ≠ ·) : (Fin n → ℝ) → (Fin n → ℝ) → Prop) :=
  fun n _ => Relations.Ne.not_well_founded

theorem left_total :
    ∀ (n : ℕ) [NeZero n], Endorelation.LeftTotal ((· ≠ ·) : (Fin n → ℝ) → (Fin n → ℝ) → Prop) :=
  fun n _ => Relations.Ne.left_total

theorem right_total :
    ∀ (n : ℕ) [NeZero n], Endorelation.RightTotal ((· ≠ ·) : (Fin n → ℝ) → (Fin n → ℝ) → Prop) :=
  fun n _ => Relations.Ne.right_total

theorem left_unique :
    ∀ (n : ℕ) [NeZero n], ¬ Endorelation.LeftUnique ((· ≠ ·) : (Fin n → ℝ) → (Fin n → ℝ) → Prop) :=
  fun n _ => Relations.Ne.not_left_unique

theorem right_unique :
    ∀ (n : ℕ) [NeZero n], ¬ Endorelation.RightUnique ((· ≠ ·) : (Fin n → ℝ) → (Fin n → ℝ) → Prop) :=
  fun n _ => Relations.Ne.not_right_unique

theorem left_euclidean :
    ∀ (n : ℕ) [NeZero n], ¬ Endorelation.LeftEuclidean ((· ≠ ·) : (Fin n → ℝ) → (Fin n → ℝ) → Prop) :=
  fun n _ => Relations.Ne.not_left_euclidean

theorem right_euclidean :
    ∀ (n : ℕ) [NeZero n], ¬ Endorelation.RightEuclidean ((· ≠ ·) : (Fin n → ℝ) → (Fin n → ℝ) → Prop) :=
  fun n _ => Relations.Ne.not_right_euclidean

theorem downward_directed :
    ∀ (n : ℕ) [NeZero n], Endorelation.DownwardDirected ((· ≠ ·) : (Fin n → ℝ) → (Fin n → ℝ) → Prop) :=
  fun n _ => Relations.Ne.downward_directed

theorem upward_directed :
    ∀ (n : ℕ) [NeZero n], Endorelation.UpwardDirected ((· ≠ ·) : (Fin n → ℝ) → (Fin n → ℝ) → Prop) :=
  fun n _ => Relations.Ne.upward_directed

theorem difunctional :
    ∀ (n : ℕ) [NeZero n], ¬ Endorelation.Difunctional ((· ≠ ·) : (Fin n → ℝ) → (Fin n → ℝ) → Prop) :=
  fun n _ => Relations.Ne.not_difunctional

theorem dense :
    ∀ (n : ℕ) [NeZero n], Endorelation.Dense ((· ≠ ·) : (Fin n → ℝ) → (Fin n → ℝ) → Prop) :=
  fun n _ => Relations.Ne.dense

theorem complete :
    ∀ (n : ℕ) [NeZero n], Endorelation.Complete ((· ≠ ·) : (Fin n → ℝ) → (Fin n → ℝ) → Prop) :=
  fun n _ => Relations.Ne.complete

theorem comparable :
    ∀ (n : ℕ) [NeZero n], ¬ Endorelation.Comparable ((· ≠ ·) : (Fin n → ℝ) → (Fin n → ℝ) → Prop) :=
  fun n _ => Relations.Ne.not_comparable

theorem incomparable :
    ∀ (n : ℕ) [NeZero n], ¬ Endorelation.Incomparable ((· ≠ ·) : (Fin n → ℝ) → (Fin n → ℝ) → Prop) :=
  fun n _ => Relations.Ne.not_incomparable

theorem trichotomous :
    ∀ (n : ℕ) [NeZero n], ¬ Endorelation.Trichotomous ((· ≠ ·) : (Fin n → ℝ) → (Fin n → ℝ) → Prop) :=
  fun n _ => Relations.Ne.not_trichotomous

theorem ferrers :
    ∀ (n : ℕ) [NeZero n], ¬ Endorelation.Ferrers ((· ≠ ·) : (Fin n → ℝ) → (Fin n → ℝ) → Prop) :=
  fun n _ => Relations.Ne.not_ferrers

theorem semitransitive :
    ∀ (n : ℕ) [NeZero n], ¬ Endorelation.Semitransitive ((· ≠ ·) : (Fin n → ℝ) → (Fin n → ℝ) → Prop) :=
  fun n _ => Relations.Ne.not_semitransitive

theorem has_increasing_pair :
    ∀ (n : ℕ) [NeZero n], ¬ Endorelation.HasIncreasingPair ((· ≠ ·) : (Fin n → ℝ) → (Fin n → ℝ) → Prop) :=
  fun n _ => Relations.Ne.not_has_increasing_pair

theorem has_least :
    ∀ (n : ℕ) [NeZero n], ¬ Endorelation.HasLeast ((· ≠ ·) : (Fin n → ℝ) → (Fin n → ℝ) → Prop) :=
  fun n _ => Relations.Ne.not_has_least

theorem has_greatest :
    ∀ (n : ℕ) [NeZero n], ¬ Endorelation.HasGreatest ((· ≠ ·) : (Fin n → ℝ) → (Fin n → ℝ) → Prop) :=
  fun n _ => Relations.Ne.not_has_greatest

theorem subsets_have_least :
    ∀ (n : ℕ) [NeZero n], ¬ Endorelation.SubsetsHaveLeast ((· ≠ ·) : (Fin n → ℝ) → (Fin n → ℝ) → Prop) :=
  fun n _ => Relations.Ne.not_subsets_have_least

theorem set_like :
    ∀ (n : ℕ) [NeZero n], Endorelation.SetLike ((· ≠ ·) : (Fin n → ℝ) → (Fin n → ℝ) → Prop) :=
  fun n _ => Endorelation.setLike _

theorem many_to_many :
    ∀ (n : ℕ) [NeZero n], Endorelation.ManyToMany ((· ≠ ·) : (Fin n → ℝ) → (Fin n → ℝ) → Prop) :=
  fun n _ => Relations.Ne.many_to_many

theorem locally_finite :
    ∀ (n : ℕ) [NeZero n], ¬ Endorelation.LocallyFinite ((· ≠ ·) : (Fin n → ℝ) → (Fin n → ℝ) → Prop) :=
  fun n _ => Between.ne

end endorelation.vector.ne
