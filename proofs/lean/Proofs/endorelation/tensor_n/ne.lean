import Mathlib.Basic.Real.Basic
import Odbas.Between
import Odbas.Relations
import Odbas.Sizes

/-! (ℝ^{i₁×…×iₙ}, ≠) -/

namespace endorelation.tensor_n.ne
open Odbas

theorem universal :
    ∀ (n : ℕ) (i : Fin n → ℕ) [∀ k, NeZero (i k)], ¬ Endorelation.Universal ((· ≠ ·) : ((∀ k, Fin (i k)) → ℝ) → ((∀ k, Fin (i k)) → ℝ) → Prop) :=
  fun n i _ => Relations.Ne.not_universal

theorem empty :
    ∀ (n : ℕ) (i : Fin n → ℕ) [∀ k, NeZero (i k)], ¬ Endorelation.Empty ((· ≠ ·) : ((∀ k, Fin (i k)) → ℝ) → ((∀ k, Fin (i k)) → ℝ) → Prop) :=
  fun n i _ => Relations.Ne.not_empty

theorem identity :
    ∀ (n : ℕ) (i : Fin n → ℕ) [∀ k, NeZero (i k)], ¬ Endorelation.Identity ((· ≠ ·) : ((∀ k, Fin (i k)) → ℝ) → ((∀ k, Fin (i k)) → ℝ) → Prop) :=
  fun n i _ => Relations.Ne.not_identity

theorem anti_identity :
    ∀ (n : ℕ) (i : Fin n → ℕ) [∀ k, NeZero (i k)], Endorelation.AntiIdentity ((· ≠ ·) : ((∀ k, Fin (i k)) → ℝ) → ((∀ k, Fin (i k)) → ℝ) → Prop) :=
  fun n i _ => Relations.Ne.anti_identity

theorem reflexive :
    ∀ (n : ℕ) (i : Fin n → ℕ) [∀ k, NeZero (i k)], ¬ Endorelation.Reflexive ((· ≠ ·) : ((∀ k, Fin (i k)) → ℝ) → ((∀ k, Fin (i k)) → ℝ) → Prop) :=
  fun n i _ => Relations.Ne.not_reflexive

theorem anti_reflexive :
    ∀ (n : ℕ) (i : Fin n → ℕ) [∀ k, NeZero (i k)], Endorelation.AntiReflexive ((· ≠ ·) : ((∀ k, Fin (i k)) → ℝ) → ((∀ k, Fin (i k)) → ℝ) → Prop) :=
  fun n i _ => Relations.Ne.anti_reflexive

theorem coreflexive :
    ∀ (n : ℕ) (i : Fin n → ℕ) [∀ k, NeZero (i k)], ¬ Endorelation.Coreflexive ((· ≠ ·) : ((∀ k, Fin (i k)) → ℝ) → ((∀ k, Fin (i k)) → ℝ) → Prop) :=
  fun n i _ => Relations.Ne.not_coreflexive

theorem anti_coreflexive :
    ∀ (n : ℕ) (i : Fin n → ℕ) [∀ k, NeZero (i k)], Endorelation.AntiCoreflexive ((· ≠ ·) : ((∀ k, Fin (i k)) → ℝ) → ((∀ k, Fin (i k)) → ℝ) → Prop) :=
  fun n i _ => Relations.Ne.anti_coreflexive

theorem left_quasi_reflexive :
    ∀ (n : ℕ) (i : Fin n → ℕ) [∀ k, NeZero (i k)], ¬ Endorelation.LeftQuasiReflexive ((· ≠ ·) : ((∀ k, Fin (i k)) → ℝ) → ((∀ k, Fin (i k)) → ℝ) → Prop) :=
  fun n i _ => Relations.Ne.not_left_quasi_reflexive

theorem right_quasi_reflexive :
    ∀ (n : ℕ) (i : Fin n → ℕ) [∀ k, NeZero (i k)], ¬ Endorelation.RightQuasiReflexive ((· ≠ ·) : ((∀ k, Fin (i k)) → ℝ) → ((∀ k, Fin (i k)) → ℝ) → Prop) :=
  fun n i _ => Relations.Ne.not_right_quasi_reflexive

theorem symmetric :
    ∀ (n : ℕ) (i : Fin n → ℕ) [∀ k, NeZero (i k)], Endorelation.Symmetric ((· ≠ ·) : ((∀ k, Fin (i k)) → ℝ) → ((∀ k, Fin (i k)) → ℝ) → Prop) :=
  fun n i _ => Relations.Ne.symmetric

theorem asymmetric :
    ∀ (n : ℕ) (i : Fin n → ℕ) [∀ k, NeZero (i k)], ¬ Endorelation.Asymmetric ((· ≠ ·) : ((∀ k, Fin (i k)) → ℝ) → ((∀ k, Fin (i k)) → ℝ) → Prop) :=
  fun n i _ => Relations.Ne.not_asymmetric

theorem anti_symmetric :
    ∀ (n : ℕ) (i : Fin n → ℕ) [∀ k, NeZero (i k)], ¬ Endorelation.AntiSymmetric ((· ≠ ·) : ((∀ k, Fin (i k)) → ℝ) → ((∀ k, Fin (i k)) → ℝ) → Prop) :=
  fun n i _ => Relations.Ne.not_anti_symmetric

theorem anti_asymmetric :
    ∀ (n : ℕ) (i : Fin n → ℕ) [∀ k, NeZero (i k)], Endorelation.AntiAsymmetric ((· ≠ ·) : ((∀ k, Fin (i k)) → ℝ) → ((∀ k, Fin (i k)) → ℝ) → Prop) :=
  fun n i _ => Relations.Ne.anti_asymmetric

theorem transitive :
    ∀ (n : ℕ) (i : Fin n → ℕ) [∀ k, NeZero (i k)], ¬ Endorelation.Transitive ((· ≠ ·) : ((∀ k, Fin (i k)) → ℝ) → ((∀ k, Fin (i k)) → ℝ) → Prop) :=
  fun n i _ => Relations.Ne.not_transitive

theorem anti_transitive :
    ∀ (n : ℕ) (i : Fin n → ℕ) [∀ k, NeZero (i k)], ¬ Endorelation.AntiTransitive ((· ≠ ·) : ((∀ k, Fin (i k)) → ℝ) → ((∀ k, Fin (i k)) → ℝ) → Prop) :=
  fun n i _ => Relations.Ne.not_anti_transitive

theorem cotransitive :
    ∀ (n : ℕ) (i : Fin n → ℕ) [∀ k, NeZero (i k)], Endorelation.Cotransitive ((· ≠ ·) : ((∀ k, Fin (i k)) → ℝ) → ((∀ k, Fin (i k)) → ℝ) → Prop) :=
  fun n i _ => Relations.Ne.cotransitive

theorem quasi_transitive :
    ∀ (n : ℕ) (i : Fin n → ℕ) [∀ k, NeZero (i k)], Endorelation.QuasiTransitive ((· ≠ ·) : ((∀ k, Fin (i k)) → ℝ) → ((∀ k, Fin (i k)) → ℝ) → Prop) :=
  fun n i _ => Relations.Ne.quasi_transitive

theorem transitivity_of_incomparability :
    ∀ (n : ℕ) (i : Fin n → ℕ) [∀ k, NeZero (i k)], Endorelation.TransitivityOfIncomparability ((· ≠ ·) : ((∀ k, Fin (i k)) → ℝ) → ((∀ k, Fin (i k)) → ℝ) → Prop) :=
  fun n i _ => Relations.Ne.transitivity_of_incomparability

theorem well_founded :
    ∀ (n : ℕ) (i : Fin n → ℕ) [∀ k, NeZero (i k)], ¬ Endorelation.WellFounded ((· ≠ ·) : ((∀ k, Fin (i k)) → ℝ) → ((∀ k, Fin (i k)) → ℝ) → Prop) :=
  fun n i _ => Relations.Ne.not_well_founded

theorem left_total :
    ∀ (n : ℕ) (i : Fin n → ℕ) [∀ k, NeZero (i k)], Endorelation.LeftTotal ((· ≠ ·) : ((∀ k, Fin (i k)) → ℝ) → ((∀ k, Fin (i k)) → ℝ) → Prop) :=
  fun n i _ => Relations.Ne.left_total

theorem right_total :
    ∀ (n : ℕ) (i : Fin n → ℕ) [∀ k, NeZero (i k)], Endorelation.RightTotal ((· ≠ ·) : ((∀ k, Fin (i k)) → ℝ) → ((∀ k, Fin (i k)) → ℝ) → Prop) :=
  fun n i _ => Relations.Ne.right_total

theorem left_unique :
    ∀ (n : ℕ) (i : Fin n → ℕ) [∀ k, NeZero (i k)], ¬ Endorelation.LeftUnique ((· ≠ ·) : ((∀ k, Fin (i k)) → ℝ) → ((∀ k, Fin (i k)) → ℝ) → Prop) :=
  fun n i _ => Relations.Ne.not_left_unique

theorem right_unique :
    ∀ (n : ℕ) (i : Fin n → ℕ) [∀ k, NeZero (i k)], ¬ Endorelation.RightUnique ((· ≠ ·) : ((∀ k, Fin (i k)) → ℝ) → ((∀ k, Fin (i k)) → ℝ) → Prop) :=
  fun n i _ => Relations.Ne.not_right_unique

theorem left_euclidean :
    ∀ (n : ℕ) (i : Fin n → ℕ) [∀ k, NeZero (i k)], ¬ Endorelation.LeftEuclidean ((· ≠ ·) : ((∀ k, Fin (i k)) → ℝ) → ((∀ k, Fin (i k)) → ℝ) → Prop) :=
  fun n i _ => Relations.Ne.not_left_euclidean

theorem right_euclidean :
    ∀ (n : ℕ) (i : Fin n → ℕ) [∀ k, NeZero (i k)], ¬ Endorelation.RightEuclidean ((· ≠ ·) : ((∀ k, Fin (i k)) → ℝ) → ((∀ k, Fin (i k)) → ℝ) → Prop) :=
  fun n i _ => Relations.Ne.not_right_euclidean

theorem downward_directed :
    ∀ (n : ℕ) (i : Fin n → ℕ) [∀ k, NeZero (i k)], Endorelation.DownwardDirected ((· ≠ ·) : ((∀ k, Fin (i k)) → ℝ) → ((∀ k, Fin (i k)) → ℝ) → Prop) :=
  fun n i _ => Relations.Ne.downward_directed

theorem upward_directed :
    ∀ (n : ℕ) (i : Fin n → ℕ) [∀ k, NeZero (i k)], Endorelation.UpwardDirected ((· ≠ ·) : ((∀ k, Fin (i k)) → ℝ) → ((∀ k, Fin (i k)) → ℝ) → Prop) :=
  fun n i _ => Relations.Ne.upward_directed

theorem difunctional :
    ∀ (n : ℕ) (i : Fin n → ℕ) [∀ k, NeZero (i k)], ¬ Endorelation.Difunctional ((· ≠ ·) : ((∀ k, Fin (i k)) → ℝ) → ((∀ k, Fin (i k)) → ℝ) → Prop) :=
  fun n i _ => Relations.Ne.not_difunctional

theorem dense :
    ∀ (n : ℕ) (i : Fin n → ℕ) [∀ k, NeZero (i k)], Endorelation.Dense ((· ≠ ·) : ((∀ k, Fin (i k)) → ℝ) → ((∀ k, Fin (i k)) → ℝ) → Prop) :=
  fun n i _ => Relations.Ne.dense

theorem complete :
    ∀ (n : ℕ) (i : Fin n → ℕ) [∀ k, NeZero (i k)], Endorelation.Complete ((· ≠ ·) : ((∀ k, Fin (i k)) → ℝ) → ((∀ k, Fin (i k)) → ℝ) → Prop) :=
  fun n i _ => Relations.Ne.complete

theorem comparable :
    ∀ (n : ℕ) (i : Fin n → ℕ) [∀ k, NeZero (i k)], ¬ Endorelation.Comparable ((· ≠ ·) : ((∀ k, Fin (i k)) → ℝ) → ((∀ k, Fin (i k)) → ℝ) → Prop) :=
  fun n i _ => Relations.Ne.not_comparable

theorem incomparable :
    ∀ (n : ℕ) (i : Fin n → ℕ) [∀ k, NeZero (i k)], ¬ Endorelation.Incomparable ((· ≠ ·) : ((∀ k, Fin (i k)) → ℝ) → ((∀ k, Fin (i k)) → ℝ) → Prop) :=
  fun n i _ => Relations.Ne.not_incomparable

theorem trichotomous :
    ∀ (n : ℕ) (i : Fin n → ℕ) [∀ k, NeZero (i k)], ¬ Endorelation.Trichotomous ((· ≠ ·) : ((∀ k, Fin (i k)) → ℝ) → ((∀ k, Fin (i k)) → ℝ) → Prop) :=
  fun n i _ => Relations.Ne.not_trichotomous

theorem ferrers :
    ∀ (n : ℕ) (i : Fin n → ℕ) [∀ k, NeZero (i k)], ¬ Endorelation.Ferrers ((· ≠ ·) : ((∀ k, Fin (i k)) → ℝ) → ((∀ k, Fin (i k)) → ℝ) → Prop) :=
  fun n i _ => Relations.Ne.not_ferrers

theorem semitransitive :
    ∀ (n : ℕ) (i : Fin n → ℕ) [∀ k, NeZero (i k)], ¬ Endorelation.Semitransitive ((· ≠ ·) : ((∀ k, Fin (i k)) → ℝ) → ((∀ k, Fin (i k)) → ℝ) → Prop) :=
  fun n i _ => Relations.Ne.not_semitransitive

theorem has_increasing_pair :
    ∀ (n : ℕ) (i : Fin n → ℕ) [∀ k, NeZero (i k)], ¬ Endorelation.HasIncreasingPair ((· ≠ ·) : ((∀ k, Fin (i k)) → ℝ) → ((∀ k, Fin (i k)) → ℝ) → Prop) :=
  fun n i _ => Relations.Ne.not_has_increasing_pair

theorem has_least :
    ∀ (n : ℕ) (i : Fin n → ℕ) [∀ k, NeZero (i k)], ¬ Endorelation.HasLeast ((· ≠ ·) : ((∀ k, Fin (i k)) → ℝ) → ((∀ k, Fin (i k)) → ℝ) → Prop) :=
  fun n i _ => Relations.Ne.not_has_least

theorem has_greatest :
    ∀ (n : ℕ) (i : Fin n → ℕ) [∀ k, NeZero (i k)], ¬ Endorelation.HasGreatest ((· ≠ ·) : ((∀ k, Fin (i k)) → ℝ) → ((∀ k, Fin (i k)) → ℝ) → Prop) :=
  fun n i _ => Relations.Ne.not_has_greatest

theorem subsets_have_least :
    ∀ (n : ℕ) (i : Fin n → ℕ) [∀ k, NeZero (i k)], ¬ Endorelation.SubsetsHaveLeast ((· ≠ ·) : ((∀ k, Fin (i k)) → ℝ) → ((∀ k, Fin (i k)) → ℝ) → Prop) :=
  fun n i _ => Relations.Ne.not_subsets_have_least

theorem set_like :
    ∀ (n : ℕ) (i : Fin n → ℕ) [∀ k, NeZero (i k)], Endorelation.SetLike ((· ≠ ·) : ((∀ k, Fin (i k)) → ℝ) → ((∀ k, Fin (i k)) → ℝ) → Prop) :=
  fun n i _ => Endorelation.setLike _

theorem many_to_many :
    ∀ (n : ℕ) (i : Fin n → ℕ) [∀ k, NeZero (i k)], Endorelation.ManyToMany ((· ≠ ·) : ((∀ k, Fin (i k)) → ℝ) → ((∀ k, Fin (i k)) → ℝ) → Prop) :=
  fun n i _ => Relations.Ne.many_to_many

theorem locally_finite :
    ∀ (n : ℕ) (i : Fin n → ℕ) [∀ k, NeZero (i k)], ¬ Endorelation.LocallyFinite ((· ≠ ·) : ((∀ k, Fin (i k)) → ℝ) → ((∀ k, Fin (i k)) → ℝ) → Prop) :=
  fun n i _ => Between.ne

end endorelation.tensor_n.ne
