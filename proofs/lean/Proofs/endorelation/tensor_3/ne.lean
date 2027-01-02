import Mathlib.Basic.Real.Basic
import Odbas.Between
import Odbas.Relations
import Odbas.Sizes

/-! (ℝ^{m×n×o}, ≠) -/

namespace endorelation.tensor_3.ne
open Odbas

theorem universal :
    ∀ (m n o : ℕ) [NeZero m] [NeZero n] [NeZero o], ¬ Endorelation.Universal ((· ≠ ·) : (Fin m → Fin n → Fin o → ℝ) → (Fin m → Fin n → Fin o → ℝ) → Prop) :=
  fun m n o _ _ _ => Relations.Ne.not_universal

theorem empty :
    ∀ (m n o : ℕ) [NeZero m] [NeZero n] [NeZero o], ¬ Endorelation.Empty ((· ≠ ·) : (Fin m → Fin n → Fin o → ℝ) → (Fin m → Fin n → Fin o → ℝ) → Prop) :=
  fun m n o _ _ _ => Relations.Ne.not_empty

theorem identity :
    ∀ (m n o : ℕ) [NeZero m] [NeZero n] [NeZero o], ¬ Endorelation.Identity ((· ≠ ·) : (Fin m → Fin n → Fin o → ℝ) → (Fin m → Fin n → Fin o → ℝ) → Prop) :=
  fun m n o _ _ _ => Relations.Ne.not_identity

theorem anti_identity :
    ∀ (m n o : ℕ) [NeZero m] [NeZero n] [NeZero o], Endorelation.AntiIdentity ((· ≠ ·) : (Fin m → Fin n → Fin o → ℝ) → (Fin m → Fin n → Fin o → ℝ) → Prop) :=
  fun m n o _ _ _ => Relations.Ne.anti_identity

theorem reflexive :
    ∀ (m n o : ℕ) [NeZero m] [NeZero n] [NeZero o], ¬ Endorelation.Reflexive ((· ≠ ·) : (Fin m → Fin n → Fin o → ℝ) → (Fin m → Fin n → Fin o → ℝ) → Prop) :=
  fun m n o _ _ _ => Relations.Ne.not_reflexive

theorem anti_reflexive :
    ∀ (m n o : ℕ) [NeZero m] [NeZero n] [NeZero o], Endorelation.AntiReflexive ((· ≠ ·) : (Fin m → Fin n → Fin o → ℝ) → (Fin m → Fin n → Fin o → ℝ) → Prop) :=
  fun m n o _ _ _ => Relations.Ne.anti_reflexive

theorem coreflexive :
    ∀ (m n o : ℕ) [NeZero m] [NeZero n] [NeZero o], ¬ Endorelation.Coreflexive ((· ≠ ·) : (Fin m → Fin n → Fin o → ℝ) → (Fin m → Fin n → Fin o → ℝ) → Prop) :=
  fun m n o _ _ _ => Relations.Ne.not_coreflexive

theorem anti_coreflexive :
    ∀ (m n o : ℕ) [NeZero m] [NeZero n] [NeZero o], Endorelation.AntiCoreflexive ((· ≠ ·) : (Fin m → Fin n → Fin o → ℝ) → (Fin m → Fin n → Fin o → ℝ) → Prop) :=
  fun m n o _ _ _ => Relations.Ne.anti_coreflexive

theorem left_quasi_reflexive :
    ∀ (m n o : ℕ) [NeZero m] [NeZero n] [NeZero o], ¬ Endorelation.LeftQuasiReflexive ((· ≠ ·) : (Fin m → Fin n → Fin o → ℝ) → (Fin m → Fin n → Fin o → ℝ) → Prop) :=
  fun m n o _ _ _ => Relations.Ne.not_left_quasi_reflexive

theorem right_quasi_reflexive :
    ∀ (m n o : ℕ) [NeZero m] [NeZero n] [NeZero o], ¬ Endorelation.RightQuasiReflexive ((· ≠ ·) : (Fin m → Fin n → Fin o → ℝ) → (Fin m → Fin n → Fin o → ℝ) → Prop) :=
  fun m n o _ _ _ => Relations.Ne.not_right_quasi_reflexive

theorem symmetric :
    ∀ (m n o : ℕ) [NeZero m] [NeZero n] [NeZero o], Endorelation.Symmetric ((· ≠ ·) : (Fin m → Fin n → Fin o → ℝ) → (Fin m → Fin n → Fin o → ℝ) → Prop) :=
  fun m n o _ _ _ => Relations.Ne.symmetric

theorem asymmetric :
    ∀ (m n o : ℕ) [NeZero m] [NeZero n] [NeZero o], ¬ Endorelation.Asymmetric ((· ≠ ·) : (Fin m → Fin n → Fin o → ℝ) → (Fin m → Fin n → Fin o → ℝ) → Prop) :=
  fun m n o _ _ _ => Relations.Ne.not_asymmetric

theorem anti_symmetric :
    ∀ (m n o : ℕ) [NeZero m] [NeZero n] [NeZero o], ¬ Endorelation.AntiSymmetric ((· ≠ ·) : (Fin m → Fin n → Fin o → ℝ) → (Fin m → Fin n → Fin o → ℝ) → Prop) :=
  fun m n o _ _ _ => Relations.Ne.not_anti_symmetric

theorem anti_asymmetric :
    ∀ (m n o : ℕ) [NeZero m] [NeZero n] [NeZero o], Endorelation.AntiAsymmetric ((· ≠ ·) : (Fin m → Fin n → Fin o → ℝ) → (Fin m → Fin n → Fin o → ℝ) → Prop) :=
  fun m n o _ _ _ => Relations.Ne.anti_asymmetric

theorem transitive :
    ∀ (m n o : ℕ) [NeZero m] [NeZero n] [NeZero o], ¬ Endorelation.Transitive ((· ≠ ·) : (Fin m → Fin n → Fin o → ℝ) → (Fin m → Fin n → Fin o → ℝ) → Prop) :=
  fun m n o _ _ _ => Relations.Ne.not_transitive

theorem anti_transitive :
    ∀ (m n o : ℕ) [NeZero m] [NeZero n] [NeZero o], ¬ Endorelation.AntiTransitive ((· ≠ ·) : (Fin m → Fin n → Fin o → ℝ) → (Fin m → Fin n → Fin o → ℝ) → Prop) :=
  fun m n o _ _ _ => Relations.Ne.not_anti_transitive

theorem cotransitive :
    ∀ (m n o : ℕ) [NeZero m] [NeZero n] [NeZero o], Endorelation.Cotransitive ((· ≠ ·) : (Fin m → Fin n → Fin o → ℝ) → (Fin m → Fin n → Fin o → ℝ) → Prop) :=
  fun m n o _ _ _ => Relations.Ne.cotransitive

theorem quasi_transitive :
    ∀ (m n o : ℕ) [NeZero m] [NeZero n] [NeZero o], Endorelation.QuasiTransitive ((· ≠ ·) : (Fin m → Fin n → Fin o → ℝ) → (Fin m → Fin n → Fin o → ℝ) → Prop) :=
  fun m n o _ _ _ => Relations.Ne.quasi_transitive

theorem transitivity_of_incomparability :
    ∀ (m n o : ℕ) [NeZero m] [NeZero n] [NeZero o], Endorelation.TransitivityOfIncomparability ((· ≠ ·) : (Fin m → Fin n → Fin o → ℝ) → (Fin m → Fin n → Fin o → ℝ) → Prop) :=
  fun m n o _ _ _ => Relations.Ne.transitivity_of_incomparability

theorem well_founded :
    ∀ (m n o : ℕ) [NeZero m] [NeZero n] [NeZero o], ¬ Endorelation.WellFounded ((· ≠ ·) : (Fin m → Fin n → Fin o → ℝ) → (Fin m → Fin n → Fin o → ℝ) → Prop) :=
  fun m n o _ _ _ => Relations.Ne.not_well_founded

theorem left_total :
    ∀ (m n o : ℕ) [NeZero m] [NeZero n] [NeZero o], Endorelation.LeftTotal ((· ≠ ·) : (Fin m → Fin n → Fin o → ℝ) → (Fin m → Fin n → Fin o → ℝ) → Prop) :=
  fun m n o _ _ _ => Relations.Ne.left_total

theorem right_total :
    ∀ (m n o : ℕ) [NeZero m] [NeZero n] [NeZero o], Endorelation.RightTotal ((· ≠ ·) : (Fin m → Fin n → Fin o → ℝ) → (Fin m → Fin n → Fin o → ℝ) → Prop) :=
  fun m n o _ _ _ => Relations.Ne.right_total

theorem left_unique :
    ∀ (m n o : ℕ) [NeZero m] [NeZero n] [NeZero o], ¬ Endorelation.LeftUnique ((· ≠ ·) : (Fin m → Fin n → Fin o → ℝ) → (Fin m → Fin n → Fin o → ℝ) → Prop) :=
  fun m n o _ _ _ => Relations.Ne.not_left_unique

theorem right_unique :
    ∀ (m n o : ℕ) [NeZero m] [NeZero n] [NeZero o], ¬ Endorelation.RightUnique ((· ≠ ·) : (Fin m → Fin n → Fin o → ℝ) → (Fin m → Fin n → Fin o → ℝ) → Prop) :=
  fun m n o _ _ _ => Relations.Ne.not_right_unique

theorem left_euclidean :
    ∀ (m n o : ℕ) [NeZero m] [NeZero n] [NeZero o], ¬ Endorelation.LeftEuclidean ((· ≠ ·) : (Fin m → Fin n → Fin o → ℝ) → (Fin m → Fin n → Fin o → ℝ) → Prop) :=
  fun m n o _ _ _ => Relations.Ne.not_left_euclidean

theorem right_euclidean :
    ∀ (m n o : ℕ) [NeZero m] [NeZero n] [NeZero o], ¬ Endorelation.RightEuclidean ((· ≠ ·) : (Fin m → Fin n → Fin o → ℝ) → (Fin m → Fin n → Fin o → ℝ) → Prop) :=
  fun m n o _ _ _ => Relations.Ne.not_right_euclidean

theorem downward_directed :
    ∀ (m n o : ℕ) [NeZero m] [NeZero n] [NeZero o], Endorelation.DownwardDirected ((· ≠ ·) : (Fin m → Fin n → Fin o → ℝ) → (Fin m → Fin n → Fin o → ℝ) → Prop) :=
  fun m n o _ _ _ => Relations.Ne.downward_directed

theorem upward_directed :
    ∀ (m n o : ℕ) [NeZero m] [NeZero n] [NeZero o], Endorelation.UpwardDirected ((· ≠ ·) : (Fin m → Fin n → Fin o → ℝ) → (Fin m → Fin n → Fin o → ℝ) → Prop) :=
  fun m n o _ _ _ => Relations.Ne.upward_directed

theorem difunctional :
    ∀ (m n o : ℕ) [NeZero m] [NeZero n] [NeZero o], ¬ Endorelation.Difunctional ((· ≠ ·) : (Fin m → Fin n → Fin o → ℝ) → (Fin m → Fin n → Fin o → ℝ) → Prop) :=
  fun m n o _ _ _ => Relations.Ne.not_difunctional

theorem dense :
    ∀ (m n o : ℕ) [NeZero m] [NeZero n] [NeZero o], Endorelation.Dense ((· ≠ ·) : (Fin m → Fin n → Fin o → ℝ) → (Fin m → Fin n → Fin o → ℝ) → Prop) :=
  fun m n o _ _ _ => Relations.Ne.dense

theorem complete :
    ∀ (m n o : ℕ) [NeZero m] [NeZero n] [NeZero o], Endorelation.Complete ((· ≠ ·) : (Fin m → Fin n → Fin o → ℝ) → (Fin m → Fin n → Fin o → ℝ) → Prop) :=
  fun m n o _ _ _ => Relations.Ne.complete

theorem comparable :
    ∀ (m n o : ℕ) [NeZero m] [NeZero n] [NeZero o], ¬ Endorelation.Comparable ((· ≠ ·) : (Fin m → Fin n → Fin o → ℝ) → (Fin m → Fin n → Fin o → ℝ) → Prop) :=
  fun m n o _ _ _ => Relations.Ne.not_comparable

theorem incomparable :
    ∀ (m n o : ℕ) [NeZero m] [NeZero n] [NeZero o], ¬ Endorelation.Incomparable ((· ≠ ·) : (Fin m → Fin n → Fin o → ℝ) → (Fin m → Fin n → Fin o → ℝ) → Prop) :=
  fun m n o _ _ _ => Relations.Ne.not_incomparable

theorem trichotomous :
    ∀ (m n o : ℕ) [NeZero m] [NeZero n] [NeZero o], ¬ Endorelation.Trichotomous ((· ≠ ·) : (Fin m → Fin n → Fin o → ℝ) → (Fin m → Fin n → Fin o → ℝ) → Prop) :=
  fun m n o _ _ _ => Relations.Ne.not_trichotomous

theorem ferrers :
    ∀ (m n o : ℕ) [NeZero m] [NeZero n] [NeZero o], ¬ Endorelation.Ferrers ((· ≠ ·) : (Fin m → Fin n → Fin o → ℝ) → (Fin m → Fin n → Fin o → ℝ) → Prop) :=
  fun m n o _ _ _ => Relations.Ne.not_ferrers

theorem semitransitive :
    ∀ (m n o : ℕ) [NeZero m] [NeZero n] [NeZero o], ¬ Endorelation.Semitransitive ((· ≠ ·) : (Fin m → Fin n → Fin o → ℝ) → (Fin m → Fin n → Fin o → ℝ) → Prop) :=
  fun m n o _ _ _ => Relations.Ne.not_semitransitive

theorem has_increasing_pair :
    ∀ (m n o : ℕ) [NeZero m] [NeZero n] [NeZero o], ¬ Endorelation.HasIncreasingPair ((· ≠ ·) : (Fin m → Fin n → Fin o → ℝ) → (Fin m → Fin n → Fin o → ℝ) → Prop) :=
  fun m n o _ _ _ => Relations.Ne.not_has_increasing_pair

theorem has_least :
    ∀ (m n o : ℕ) [NeZero m] [NeZero n] [NeZero o], ¬ Endorelation.HasLeast ((· ≠ ·) : (Fin m → Fin n → Fin o → ℝ) → (Fin m → Fin n → Fin o → ℝ) → Prop) :=
  fun m n o _ _ _ => Relations.Ne.not_has_least

theorem has_greatest :
    ∀ (m n o : ℕ) [NeZero m] [NeZero n] [NeZero o], ¬ Endorelation.HasGreatest ((· ≠ ·) : (Fin m → Fin n → Fin o → ℝ) → (Fin m → Fin n → Fin o → ℝ) → Prop) :=
  fun m n o _ _ _ => Relations.Ne.not_has_greatest

theorem subsets_have_least :
    ∀ (m n o : ℕ) [NeZero m] [NeZero n] [NeZero o], ¬ Endorelation.SubsetsHaveLeast ((· ≠ ·) : (Fin m → Fin n → Fin o → ℝ) → (Fin m → Fin n → Fin o → ℝ) → Prop) :=
  fun m n o _ _ _ => Relations.Ne.not_subsets_have_least

theorem set_like :
    ∀ (m n o : ℕ) [NeZero m] [NeZero n] [NeZero o], Endorelation.SetLike ((· ≠ ·) : (Fin m → Fin n → Fin o → ℝ) → (Fin m → Fin n → Fin o → ℝ) → Prop) :=
  fun m n o _ _ _ => Endorelation.setLike _

theorem many_to_many :
    ∀ (m n o : ℕ) [NeZero m] [NeZero n] [NeZero o], Endorelation.ManyToMany ((· ≠ ·) : (Fin m → Fin n → Fin o → ℝ) → (Fin m → Fin n → Fin o → ℝ) → Prop) :=
  fun m n o _ _ _ => Relations.Ne.many_to_many

theorem locally_finite :
    ∀ (m n o : ℕ) [NeZero m] [NeZero n] [NeZero o], ¬ Endorelation.LocallyFinite ((· ≠ ·) : (Fin m → Fin n → Fin o → ℝ) → (Fin m → Fin n → Fin o → ℝ) → Prop) :=
  fun m n o _ _ _ => Between.ne

end endorelation.tensor_3.ne
