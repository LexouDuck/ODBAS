import Mathlib.Basic.Real.Basic
import Mathlib.Data.Matrix.Mul
import Odbas.Between
import Odbas.Matrices
import Odbas.Relations
import Odbas.Sizes

/-! (ℝ^{n×n}, ≠) -/

namespace endorelation.square_matrix.ne
open Odbas

theorem universal :
    ∀ (n : ℕ) [NeZero n], ¬ Endorelation.Universal ((· ≠ ·) : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ → Prop) :=
  fun n _ => Relations.Ne.not_universal

theorem empty :
    ∀ (n : ℕ) [NeZero n], ¬ Endorelation.Empty ((· ≠ ·) : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ → Prop) :=
  fun n _ => Relations.Ne.not_empty

theorem identity :
    ∀ (n : ℕ) [NeZero n], ¬ Endorelation.Identity ((· ≠ ·) : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ → Prop) :=
  fun n _ => Relations.Ne.not_identity

theorem anti_identity :
    ∀ (n : ℕ) [NeZero n], Endorelation.AntiIdentity ((· ≠ ·) : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ → Prop) :=
  fun n _ => Relations.Ne.anti_identity

theorem reflexive :
    ∀ (n : ℕ) [NeZero n], ¬ Endorelation.Reflexive ((· ≠ ·) : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ → Prop) :=
  fun n _ => Relations.Ne.not_reflexive

theorem anti_reflexive :
    ∀ (n : ℕ) [NeZero n], Endorelation.AntiReflexive ((· ≠ ·) : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ → Prop) :=
  fun n _ => Relations.Ne.anti_reflexive

theorem coreflexive :
    ∀ (n : ℕ) [NeZero n], ¬ Endorelation.Coreflexive ((· ≠ ·) : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ → Prop) :=
  fun n _ => Relations.Ne.not_coreflexive

theorem anti_coreflexive :
    ∀ (n : ℕ) [NeZero n], Endorelation.AntiCoreflexive ((· ≠ ·) : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ → Prop) :=
  fun n _ => Relations.Ne.anti_coreflexive

theorem left_quasi_reflexive :
    ∀ (n : ℕ) [NeZero n], ¬ Endorelation.LeftQuasiReflexive ((· ≠ ·) : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ → Prop) :=
  fun n _ => Relations.Ne.not_left_quasi_reflexive

theorem right_quasi_reflexive :
    ∀ (n : ℕ) [NeZero n], ¬ Endorelation.RightQuasiReflexive ((· ≠ ·) : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ → Prop) :=
  fun n _ => Relations.Ne.not_right_quasi_reflexive

theorem symmetric :
    ∀ (n : ℕ) [NeZero n], Endorelation.Symmetric ((· ≠ ·) : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ → Prop) :=
  fun n _ => Relations.Ne.symmetric

theorem asymmetric :
    ∀ (n : ℕ) [NeZero n], ¬ Endorelation.Asymmetric ((· ≠ ·) : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ → Prop) :=
  fun n _ => Relations.Ne.not_asymmetric

theorem anti_symmetric :
    ∀ (n : ℕ) [NeZero n], ¬ Endorelation.AntiSymmetric ((· ≠ ·) : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ → Prop) :=
  fun n _ => Relations.Ne.not_anti_symmetric

theorem anti_asymmetric :
    ∀ (n : ℕ) [NeZero n], Endorelation.AntiAsymmetric ((· ≠ ·) : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ → Prop) :=
  fun n _ => Relations.Ne.anti_asymmetric

theorem transitive :
    ∀ (n : ℕ) [NeZero n], ¬ Endorelation.Transitive ((· ≠ ·) : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ → Prop) :=
  fun n _ => Relations.Ne.not_transitive

theorem anti_transitive :
    ∀ (n : ℕ) [NeZero n], ¬ Endorelation.AntiTransitive ((· ≠ ·) : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ → Prop) :=
  fun n _ => Relations.Ne.not_anti_transitive

theorem cotransitive :
    ∀ (n : ℕ) [NeZero n], Endorelation.Cotransitive ((· ≠ ·) : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ → Prop) :=
  fun n _ => Relations.Ne.cotransitive

theorem quasi_transitive :
    ∀ (n : ℕ) [NeZero n], Endorelation.QuasiTransitive ((· ≠ ·) : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ → Prop) :=
  fun n _ => Relations.Ne.quasi_transitive

theorem transitivity_of_incomparability :
    ∀ (n : ℕ) [NeZero n], Endorelation.TransitivityOfIncomparability ((· ≠ ·) : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ → Prop) :=
  fun n _ => Relations.Ne.transitivity_of_incomparability

theorem well_founded :
    ∀ (n : ℕ) [NeZero n], ¬ Endorelation.WellFounded ((· ≠ ·) : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ → Prop) :=
  fun n _ => Relations.Ne.not_well_founded

theorem left_total :
    ∀ (n : ℕ) [NeZero n], Endorelation.LeftTotal ((· ≠ ·) : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ → Prop) :=
  fun n _ => Relations.Ne.left_total

theorem right_total :
    ∀ (n : ℕ) [NeZero n], Endorelation.RightTotal ((· ≠ ·) : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ → Prop) :=
  fun n _ => Relations.Ne.right_total

theorem left_unique :
    ∀ (n : ℕ) [NeZero n], ¬ Endorelation.LeftUnique ((· ≠ ·) : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ → Prop) :=
  fun n _ => Relations.Ne.not_left_unique

theorem right_unique :
    ∀ (n : ℕ) [NeZero n], ¬ Endorelation.RightUnique ((· ≠ ·) : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ → Prop) :=
  fun n _ => Relations.Ne.not_right_unique

theorem left_euclidean :
    ∀ (n : ℕ) [NeZero n], ¬ Endorelation.LeftEuclidean ((· ≠ ·) : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ → Prop) :=
  fun n _ => Relations.Ne.not_left_euclidean

theorem right_euclidean :
    ∀ (n : ℕ) [NeZero n], ¬ Endorelation.RightEuclidean ((· ≠ ·) : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ → Prop) :=
  fun n _ => Relations.Ne.not_right_euclidean

theorem downward_directed :
    ∀ (n : ℕ) [NeZero n], Endorelation.DownwardDirected ((· ≠ ·) : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ → Prop) :=
  fun n _ => Relations.Ne.downward_directed

theorem upward_directed :
    ∀ (n : ℕ) [NeZero n], Endorelation.UpwardDirected ((· ≠ ·) : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ → Prop) :=
  fun n _ => Relations.Ne.upward_directed

theorem difunctional :
    ∀ (n : ℕ) [NeZero n], ¬ Endorelation.Difunctional ((· ≠ ·) : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ → Prop) :=
  fun n _ => Relations.Ne.not_difunctional

theorem dense :
    ∀ (n : ℕ) [NeZero n], Endorelation.Dense ((· ≠ ·) : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ → Prop) :=
  fun n _ => Relations.Ne.dense

theorem complete :
    ∀ (n : ℕ) [NeZero n], Endorelation.Complete ((· ≠ ·) : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ → Prop) :=
  fun n _ => Relations.Ne.complete

theorem comparable :
    ∀ (n : ℕ) [NeZero n], ¬ Endorelation.Comparable ((· ≠ ·) : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ → Prop) :=
  fun n _ => Relations.Ne.not_comparable

theorem incomparable :
    ∀ (n : ℕ) [NeZero n], ¬ Endorelation.Incomparable ((· ≠ ·) : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ → Prop) :=
  fun n _ => Relations.Ne.not_incomparable

theorem trichotomous :
    ∀ (n : ℕ) [NeZero n], ¬ Endorelation.Trichotomous ((· ≠ ·) : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ → Prop) :=
  fun n _ => Relations.Ne.not_trichotomous

theorem ferrers :
    ∀ (n : ℕ) [NeZero n], ¬ Endorelation.Ferrers ((· ≠ ·) : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ → Prop) :=
  fun n _ => Relations.Ne.not_ferrers

theorem semitransitive :
    ∀ (n : ℕ) [NeZero n], ¬ Endorelation.Semitransitive ((· ≠ ·) : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ → Prop) :=
  fun n _ => Relations.Ne.not_semitransitive

theorem has_increasing_pair :
    ∀ (n : ℕ) [NeZero n], ¬ Endorelation.HasIncreasingPair ((· ≠ ·) : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ → Prop) :=
  fun n _ => Relations.Ne.not_has_increasing_pair

theorem has_least :
    ∀ (n : ℕ) [NeZero n], ¬ Endorelation.HasLeast ((· ≠ ·) : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ → Prop) :=
  fun n _ => Relations.Ne.not_has_least

theorem has_greatest :
    ∀ (n : ℕ) [NeZero n], ¬ Endorelation.HasGreatest ((· ≠ ·) : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ → Prop) :=
  fun n _ => Relations.Ne.not_has_greatest

theorem subsets_have_least :
    ∀ (n : ℕ) [NeZero n], ¬ Endorelation.SubsetsHaveLeast ((· ≠ ·) : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ → Prop) :=
  fun n _ => Relations.Ne.not_subsets_have_least

theorem set_like :
    ∀ (n : ℕ) [NeZero n], Endorelation.SetLike ((· ≠ ·) : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ → Prop) :=
  fun n _ => Endorelation.setLike _

theorem many_to_many :
    ∀ (n : ℕ) [NeZero n], Endorelation.ManyToMany ((· ≠ ·) : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ → Prop) :=
  fun n _ => Relations.Ne.many_to_many

theorem locally_finite :
    ∀ (n : ℕ) [NeZero n], ¬ Endorelation.LocallyFinite ((· ≠ ·) : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ → Prop) :=
  fun n _ => Between.ne

end endorelation.square_matrix.ne
