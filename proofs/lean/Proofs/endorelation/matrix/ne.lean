import Mathlib.Basic.Real.Basic
import Mathlib.Data.Matrix.Mul
import Odbas.Between
import Odbas.Matrices
import Odbas.Relations
import Odbas.Sizes

/-! (ℝ^{m×n}, ≠) -/

namespace endorelation.matrix.ne
open Odbas

theorem universal :
    ∀ (m n : ℕ) [NeZero m] [NeZero n], ¬ Endorelation.Universal ((· ≠ ·) : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ → Prop) :=
  fun m n _ _ => Relations.Ne.not_universal

theorem empty :
    ∀ (m n : ℕ) [NeZero m] [NeZero n], ¬ Endorelation.Empty ((· ≠ ·) : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ → Prop) :=
  fun m n _ _ => Relations.Ne.not_empty

theorem identity :
    ∀ (m n : ℕ) [NeZero m] [NeZero n], ¬ Endorelation.Identity ((· ≠ ·) : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ → Prop) :=
  fun m n _ _ => Relations.Ne.not_identity

theorem anti_identity :
    ∀ (m n : ℕ) [NeZero m] [NeZero n], Endorelation.AntiIdentity ((· ≠ ·) : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ → Prop) :=
  fun m n _ _ => Relations.Ne.anti_identity

theorem reflexive :
    ∀ (m n : ℕ) [NeZero m] [NeZero n], ¬ Endorelation.Reflexive ((· ≠ ·) : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ → Prop) :=
  fun m n _ _ => Relations.Ne.not_reflexive

theorem anti_reflexive :
    ∀ (m n : ℕ) [NeZero m] [NeZero n], Endorelation.AntiReflexive ((· ≠ ·) : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ → Prop) :=
  fun m n _ _ => Relations.Ne.anti_reflexive

theorem coreflexive :
    ∀ (m n : ℕ) [NeZero m] [NeZero n], ¬ Endorelation.Coreflexive ((· ≠ ·) : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ → Prop) :=
  fun m n _ _ => Relations.Ne.not_coreflexive

theorem anti_coreflexive :
    ∀ (m n : ℕ) [NeZero m] [NeZero n], Endorelation.AntiCoreflexive ((· ≠ ·) : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ → Prop) :=
  fun m n _ _ => Relations.Ne.anti_coreflexive

theorem left_quasi_reflexive :
    ∀ (m n : ℕ) [NeZero m] [NeZero n], ¬ Endorelation.LeftQuasiReflexive ((· ≠ ·) : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ → Prop) :=
  fun m n _ _ => Relations.Ne.not_left_quasi_reflexive

theorem right_quasi_reflexive :
    ∀ (m n : ℕ) [NeZero m] [NeZero n], ¬ Endorelation.RightQuasiReflexive ((· ≠ ·) : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ → Prop) :=
  fun m n _ _ => Relations.Ne.not_right_quasi_reflexive

theorem symmetric :
    ∀ (m n : ℕ) [NeZero m] [NeZero n], Endorelation.Symmetric ((· ≠ ·) : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ → Prop) :=
  fun m n _ _ => Relations.Ne.symmetric

theorem asymmetric :
    ∀ (m n : ℕ) [NeZero m] [NeZero n], ¬ Endorelation.Asymmetric ((· ≠ ·) : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ → Prop) :=
  fun m n _ _ => Relations.Ne.not_asymmetric

theorem anti_symmetric :
    ∀ (m n : ℕ) [NeZero m] [NeZero n], ¬ Endorelation.AntiSymmetric ((· ≠ ·) : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ → Prop) :=
  fun m n _ _ => Relations.Ne.not_anti_symmetric

theorem anti_asymmetric :
    ∀ (m n : ℕ) [NeZero m] [NeZero n], Endorelation.AntiAsymmetric ((· ≠ ·) : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ → Prop) :=
  fun m n _ _ => Relations.Ne.anti_asymmetric

theorem transitive :
    ∀ (m n : ℕ) [NeZero m] [NeZero n], ¬ Endorelation.Transitive ((· ≠ ·) : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ → Prop) :=
  fun m n _ _ => Relations.Ne.not_transitive

theorem anti_transitive :
    ∀ (m n : ℕ) [NeZero m] [NeZero n], ¬ Endorelation.AntiTransitive ((· ≠ ·) : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ → Prop) :=
  fun m n _ _ => Relations.Ne.not_anti_transitive

theorem cotransitive :
    ∀ (m n : ℕ) [NeZero m] [NeZero n], Endorelation.Cotransitive ((· ≠ ·) : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ → Prop) :=
  fun m n _ _ => Relations.Ne.cotransitive

theorem quasi_transitive :
    ∀ (m n : ℕ) [NeZero m] [NeZero n], Endorelation.QuasiTransitive ((· ≠ ·) : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ → Prop) :=
  fun m n _ _ => Relations.Ne.quasi_transitive

theorem transitivity_of_incomparability :
    ∀ (m n : ℕ) [NeZero m] [NeZero n], Endorelation.TransitivityOfIncomparability ((· ≠ ·) : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ → Prop) :=
  fun m n _ _ => Relations.Ne.transitivity_of_incomparability

theorem well_founded :
    ∀ (m n : ℕ) [NeZero m] [NeZero n], ¬ Endorelation.WellFounded ((· ≠ ·) : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ → Prop) :=
  fun m n _ _ => Relations.Ne.not_well_founded

theorem left_total :
    ∀ (m n : ℕ) [NeZero m] [NeZero n], Endorelation.LeftTotal ((· ≠ ·) : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ → Prop) :=
  fun m n _ _ => Relations.Ne.left_total

theorem right_total :
    ∀ (m n : ℕ) [NeZero m] [NeZero n], Endorelation.RightTotal ((· ≠ ·) : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ → Prop) :=
  fun m n _ _ => Relations.Ne.right_total

theorem left_unique :
    ∀ (m n : ℕ) [NeZero m] [NeZero n], ¬ Endorelation.LeftUnique ((· ≠ ·) : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ → Prop) :=
  fun m n _ _ => Relations.Ne.not_left_unique

theorem right_unique :
    ∀ (m n : ℕ) [NeZero m] [NeZero n], ¬ Endorelation.RightUnique ((· ≠ ·) : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ → Prop) :=
  fun m n _ _ => Relations.Ne.not_right_unique

theorem left_euclidean :
    ∀ (m n : ℕ) [NeZero m] [NeZero n], ¬ Endorelation.LeftEuclidean ((· ≠ ·) : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ → Prop) :=
  fun m n _ _ => Relations.Ne.not_left_euclidean

theorem right_euclidean :
    ∀ (m n : ℕ) [NeZero m] [NeZero n], ¬ Endorelation.RightEuclidean ((· ≠ ·) : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ → Prop) :=
  fun m n _ _ => Relations.Ne.not_right_euclidean

theorem downward_directed :
    ∀ (m n : ℕ) [NeZero m] [NeZero n], Endorelation.DownwardDirected ((· ≠ ·) : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ → Prop) :=
  fun m n _ _ => Relations.Ne.downward_directed

theorem upward_directed :
    ∀ (m n : ℕ) [NeZero m] [NeZero n], Endorelation.UpwardDirected ((· ≠ ·) : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ → Prop) :=
  fun m n _ _ => Relations.Ne.upward_directed

theorem difunctional :
    ∀ (m n : ℕ) [NeZero m] [NeZero n], ¬ Endorelation.Difunctional ((· ≠ ·) : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ → Prop) :=
  fun m n _ _ => Relations.Ne.not_difunctional

theorem dense :
    ∀ (m n : ℕ) [NeZero m] [NeZero n], Endorelation.Dense ((· ≠ ·) : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ → Prop) :=
  fun m n _ _ => Relations.Ne.dense

theorem complete :
    ∀ (m n : ℕ) [NeZero m] [NeZero n], Endorelation.Complete ((· ≠ ·) : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ → Prop) :=
  fun m n _ _ => Relations.Ne.complete

theorem comparable :
    ∀ (m n : ℕ) [NeZero m] [NeZero n], ¬ Endorelation.Comparable ((· ≠ ·) : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ → Prop) :=
  fun m n _ _ => Relations.Ne.not_comparable

theorem incomparable :
    ∀ (m n : ℕ) [NeZero m] [NeZero n], ¬ Endorelation.Incomparable ((· ≠ ·) : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ → Prop) :=
  fun m n _ _ => Relations.Ne.not_incomparable

theorem trichotomous :
    ∀ (m n : ℕ) [NeZero m] [NeZero n], ¬ Endorelation.Trichotomous ((· ≠ ·) : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ → Prop) :=
  fun m n _ _ => Relations.Ne.not_trichotomous

theorem ferrers :
    ∀ (m n : ℕ) [NeZero m] [NeZero n], ¬ Endorelation.Ferrers ((· ≠ ·) : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ → Prop) :=
  fun m n _ _ => Relations.Ne.not_ferrers

theorem semitransitive :
    ∀ (m n : ℕ) [NeZero m] [NeZero n], ¬ Endorelation.Semitransitive ((· ≠ ·) : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ → Prop) :=
  fun m n _ _ => Relations.Ne.not_semitransitive

theorem has_increasing_pair :
    ∀ (m n : ℕ) [NeZero m] [NeZero n], ¬ Endorelation.HasIncreasingPair ((· ≠ ·) : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ → Prop) :=
  fun m n _ _ => Relations.Ne.not_has_increasing_pair

theorem has_least :
    ∀ (m n : ℕ) [NeZero m] [NeZero n], ¬ Endorelation.HasLeast ((· ≠ ·) : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ → Prop) :=
  fun m n _ _ => Relations.Ne.not_has_least

theorem has_greatest :
    ∀ (m n : ℕ) [NeZero m] [NeZero n], ¬ Endorelation.HasGreatest ((· ≠ ·) : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ → Prop) :=
  fun m n _ _ => Relations.Ne.not_has_greatest

theorem subsets_have_least :
    ∀ (m n : ℕ) [NeZero m] [NeZero n], ¬ Endorelation.SubsetsHaveLeast ((· ≠ ·) : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ → Prop) :=
  fun m n _ _ => Relations.Ne.not_subsets_have_least

theorem set_like :
    ∀ (m n : ℕ) [NeZero m] [NeZero n], Endorelation.SetLike ((· ≠ ·) : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ → Prop) :=
  fun m n _ _ => Endorelation.setLike _

theorem many_to_many :
    ∀ (m n : ℕ) [NeZero m] [NeZero n], Endorelation.ManyToMany ((· ≠ ·) : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ → Prop) :=
  fun m n _ _ => Relations.Ne.many_to_many

theorem locally_finite :
    ∀ (m n : ℕ) [NeZero m] [NeZero n], ¬ Endorelation.LocallyFinite ((· ≠ ·) : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ → Prop) :=
  fun m n _ _ => Between.ne

end endorelation.matrix.ne
