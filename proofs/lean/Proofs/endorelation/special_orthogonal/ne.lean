import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Tactic.NormNum
import Odbas.Between
import Odbas.Relations
import Odbas.Sizes

/-! (SO(n), ≠) -/

namespace endorelation.special_orthogonal.ne
open Odbas

theorem universal :
    ∀ (n : ℕ) [NeZero n], ¬ Endorelation.Universal ((· ≠ ·) : Matrix.specialOrthogonalGroup (Fin n) ℝ → Matrix.specialOrthogonalGroup (Fin n) ℝ → Prop) :=
  fun n _ => Relations.Ne.not_universal

theorem empty :
    ¬ ∀ (n : ℕ) [NeZero n], Endorelation.Empty ((· ≠ ·) : Matrix.specialOrthogonalGroup (Fin n) ℝ → Matrix.specialOrthogonalGroup (Fin n) ℝ → Prop) :=
  fun h => Relations.Ne.not_empty (S := Matrix.specialOrthogonalGroup (Fin 2) ℝ) (h 2)

theorem identity :
    ∀ (n : ℕ) [NeZero n], ¬ Endorelation.Identity ((· ≠ ·) : Matrix.specialOrthogonalGroup (Fin n) ℝ → Matrix.specialOrthogonalGroup (Fin n) ℝ → Prop) :=
  fun n _ => Relations.Ne.not_identity

theorem anti_identity :
    ∀ (n : ℕ) [NeZero n], Endorelation.AntiIdentity ((· ≠ ·) : Matrix.specialOrthogonalGroup (Fin n) ℝ → Matrix.specialOrthogonalGroup (Fin n) ℝ → Prop) :=
  fun n _ => Relations.Ne.anti_identity

theorem reflexive :
    ∀ (n : ℕ) [NeZero n], ¬ Endorelation.Reflexive ((· ≠ ·) : Matrix.specialOrthogonalGroup (Fin n) ℝ → Matrix.specialOrthogonalGroup (Fin n) ℝ → Prop) :=
  fun n _ => Relations.Ne.not_reflexive

theorem anti_reflexive :
    ∀ (n : ℕ) [NeZero n], Endorelation.AntiReflexive ((· ≠ ·) : Matrix.specialOrthogonalGroup (Fin n) ℝ → Matrix.specialOrthogonalGroup (Fin n) ℝ → Prop) :=
  fun n _ => Relations.Ne.anti_reflexive

theorem coreflexive :
    ¬ ∀ (n : ℕ) [NeZero n], Endorelation.Coreflexive ((· ≠ ·) : Matrix.specialOrthogonalGroup (Fin n) ℝ → Matrix.specialOrthogonalGroup (Fin n) ℝ → Prop) :=
  fun h => Relations.Ne.not_coreflexive (S := Matrix.specialOrthogonalGroup (Fin 2) ℝ) (h 2)

theorem anti_coreflexive :
    ∀ (n : ℕ) [NeZero n], Endorelation.AntiCoreflexive ((· ≠ ·) : Matrix.specialOrthogonalGroup (Fin n) ℝ → Matrix.specialOrthogonalGroup (Fin n) ℝ → Prop) :=
  fun n _ => Relations.Ne.anti_coreflexive

theorem left_quasi_reflexive :
    ¬ ∀ (n : ℕ) [NeZero n], Endorelation.LeftQuasiReflexive ((· ≠ ·) : Matrix.specialOrthogonalGroup (Fin n) ℝ → Matrix.specialOrthogonalGroup (Fin n) ℝ → Prop) :=
  fun h => Relations.Ne.not_left_quasi_reflexive (S := Matrix.specialOrthogonalGroup (Fin 2) ℝ) (h 2)

theorem right_quasi_reflexive :
    ¬ ∀ (n : ℕ) [NeZero n], Endorelation.RightQuasiReflexive ((· ≠ ·) : Matrix.specialOrthogonalGroup (Fin n) ℝ → Matrix.specialOrthogonalGroup (Fin n) ℝ → Prop) :=
  fun h => Relations.Ne.not_right_quasi_reflexive (S := Matrix.specialOrthogonalGroup (Fin 2) ℝ) (h 2)

theorem symmetric :
    ∀ (n : ℕ) [NeZero n], Endorelation.Symmetric ((· ≠ ·) : Matrix.specialOrthogonalGroup (Fin n) ℝ → Matrix.specialOrthogonalGroup (Fin n) ℝ → Prop) :=
  fun n _ => Relations.Ne.symmetric

theorem asymmetric :
    ¬ ∀ (n : ℕ) [NeZero n], Endorelation.Asymmetric ((· ≠ ·) : Matrix.specialOrthogonalGroup (Fin n) ℝ → Matrix.specialOrthogonalGroup (Fin n) ℝ → Prop) :=
  fun h => Relations.Ne.not_asymmetric (S := Matrix.specialOrthogonalGroup (Fin 2) ℝ) (h 2)

theorem anti_symmetric :
    ¬ ∀ (n : ℕ) [NeZero n], Endorelation.AntiSymmetric ((· ≠ ·) : Matrix.specialOrthogonalGroup (Fin n) ℝ → Matrix.specialOrthogonalGroup (Fin n) ℝ → Prop) :=
  fun h => Relations.Ne.not_anti_symmetric (S := Matrix.specialOrthogonalGroup (Fin 2) ℝ) (h 2)

theorem anti_asymmetric :
    ∀ (n : ℕ) [NeZero n], Endorelation.AntiAsymmetric ((· ≠ ·) : Matrix.specialOrthogonalGroup (Fin n) ℝ → Matrix.specialOrthogonalGroup (Fin n) ℝ → Prop) :=
  fun n _ => Relations.Ne.anti_asymmetric

theorem transitive :
    ¬ ∀ (n : ℕ) [NeZero n], Endorelation.Transitive ((· ≠ ·) : Matrix.specialOrthogonalGroup (Fin n) ℝ → Matrix.specialOrthogonalGroup (Fin n) ℝ → Prop) :=
  fun h => Relations.Ne.not_transitive (S := Matrix.specialOrthogonalGroup (Fin 2) ℝ) (h 2)

theorem anti_transitive :
    ¬ ∀ (n : ℕ) [NeZero n], Endorelation.AntiTransitive ((· ≠ ·) : Matrix.specialOrthogonalGroup (Fin n) ℝ → Matrix.specialOrthogonalGroup (Fin n) ℝ → Prop) :=
  fun h => Relations.Ne.not_anti_transitive (S := Matrix.specialOrthogonalGroup (Fin 2) ℝ) (h 2)

theorem cotransitive :
    ∀ (n : ℕ) [NeZero n], Endorelation.Cotransitive ((· ≠ ·) : Matrix.specialOrthogonalGroup (Fin n) ℝ → Matrix.specialOrthogonalGroup (Fin n) ℝ → Prop) :=
  fun n _ => Relations.Ne.cotransitive

theorem quasi_transitive :
    ∀ (n : ℕ) [NeZero n], Endorelation.QuasiTransitive ((· ≠ ·) : Matrix.specialOrthogonalGroup (Fin n) ℝ → Matrix.specialOrthogonalGroup (Fin n) ℝ → Prop) :=
  fun n _ => Relations.Ne.quasi_transitive

theorem transitivity_of_incomparability :
    ∀ (n : ℕ) [NeZero n], Endorelation.TransitivityOfIncomparability ((· ≠ ·) : Matrix.specialOrthogonalGroup (Fin n) ℝ → Matrix.specialOrthogonalGroup (Fin n) ℝ → Prop) :=
  fun n _ => Relations.Ne.transitivity_of_incomparability

theorem well_founded :
    ¬ ∀ (n : ℕ) [NeZero n], Endorelation.WellFounded ((· ≠ ·) : Matrix.specialOrthogonalGroup (Fin n) ℝ → Matrix.specialOrthogonalGroup (Fin n) ℝ → Prop) :=
  fun h => Relations.Ne.not_well_founded (S := Matrix.specialOrthogonalGroup (Fin 2) ℝ) (h 2)

theorem left_total :
    ¬ ∀ (n : ℕ) [NeZero n], Endorelation.LeftTotal ((· ≠ ·) : Matrix.specialOrthogonalGroup (Fin n) ℝ → Matrix.specialOrthogonalGroup (Fin n) ℝ → Prop) :=
  fun h => Relations.Ne.not_left_total_of_one (S := Matrix.specialOrthogonalGroup (Fin 1) ℝ) (h 1)

theorem right_total :
    ¬ ∀ (n : ℕ) [NeZero n], Endorelation.RightTotal ((· ≠ ·) : Matrix.specialOrthogonalGroup (Fin n) ℝ → Matrix.specialOrthogonalGroup (Fin n) ℝ → Prop) :=
  fun h => Relations.Ne.not_right_total_of_one (S := Matrix.specialOrthogonalGroup (Fin 1) ℝ) (h 1)

theorem left_unique :
    ¬ ∀ (n : ℕ) [NeZero n], Endorelation.LeftUnique ((· ≠ ·) : Matrix.specialOrthogonalGroup (Fin n) ℝ → Matrix.specialOrthogonalGroup (Fin n) ℝ → Prop) :=
  fun h => Relations.Ne.not_left_unique (S := Matrix.specialOrthogonalGroup (Fin 2) ℝ) (h 2)

theorem right_unique :
    ¬ ∀ (n : ℕ) [NeZero n], Endorelation.RightUnique ((· ≠ ·) : Matrix.specialOrthogonalGroup (Fin n) ℝ → Matrix.specialOrthogonalGroup (Fin n) ℝ → Prop) :=
  fun h => Relations.Ne.not_right_unique (S := Matrix.specialOrthogonalGroup (Fin 2) ℝ) (h 2)

theorem left_euclidean :
    ¬ ∀ (n : ℕ) [NeZero n], Endorelation.LeftEuclidean ((· ≠ ·) : Matrix.specialOrthogonalGroup (Fin n) ℝ → Matrix.specialOrthogonalGroup (Fin n) ℝ → Prop) :=
  fun h => Relations.Ne.not_left_euclidean (S := Matrix.specialOrthogonalGroup (Fin 2) ℝ) (h 2)

theorem right_euclidean :
    ¬ ∀ (n : ℕ) [NeZero n], Endorelation.RightEuclidean ((· ≠ ·) : Matrix.specialOrthogonalGroup (Fin n) ℝ → Matrix.specialOrthogonalGroup (Fin n) ℝ → Prop) :=
  fun h => Relations.Ne.not_right_euclidean (S := Matrix.specialOrthogonalGroup (Fin 2) ℝ) (h 2)

theorem downward_directed :
    ¬ ∀ (n : ℕ) [NeZero n], Endorelation.DownwardDirected ((· ≠ ·) : Matrix.specialOrthogonalGroup (Fin n) ℝ → Matrix.specialOrthogonalGroup (Fin n) ℝ → Prop) :=
  fun h => Relations.Ne.not_downward_directed_of_one (S := Matrix.specialOrthogonalGroup (Fin 1) ℝ) (h 1)

theorem upward_directed :
    ¬ ∀ (n : ℕ) [NeZero n], Endorelation.UpwardDirected ((· ≠ ·) : Matrix.specialOrthogonalGroup (Fin n) ℝ → Matrix.specialOrthogonalGroup (Fin n) ℝ → Prop) :=
  fun h => Relations.Ne.not_upward_directed_of_one (S := Matrix.specialOrthogonalGroup (Fin 1) ℝ) (h 1)

theorem difunctional :
    ¬ ∀ (n : ℕ) [NeZero n], Endorelation.Difunctional ((· ≠ ·) : Matrix.specialOrthogonalGroup (Fin n) ℝ → Matrix.specialOrthogonalGroup (Fin n) ℝ → Prop) :=
  fun h => Relations.Ne.not_difunctional (S := Matrix.specialOrthogonalGroup (Fin 2) ℝ) (h 2)

theorem dense :
    ∀ (n : ℕ) [NeZero n], Endorelation.Dense ((· ≠ ·) : Matrix.specialOrthogonalGroup (Fin n) ℝ → Matrix.specialOrthogonalGroup (Fin n) ℝ → Prop) :=
  fun n _ => Relations.Ne.dense_unless_two (Sizes.rotations n)

theorem complete :
    ∀ (n : ℕ) [NeZero n], Endorelation.Complete ((· ≠ ·) : Matrix.specialOrthogonalGroup (Fin n) ℝ → Matrix.specialOrthogonalGroup (Fin n) ℝ → Prop) :=
  fun n _ => Relations.Ne.complete

theorem comparable :
    ∀ (n : ℕ) [NeZero n], ¬ Endorelation.Comparable ((· ≠ ·) : Matrix.specialOrthogonalGroup (Fin n) ℝ → Matrix.specialOrthogonalGroup (Fin n) ℝ → Prop) :=
  fun n _ => Relations.Ne.not_comparable

theorem incomparable :
    ¬ ∀ (n : ℕ) [NeZero n], Endorelation.Incomparable ((· ≠ ·) : Matrix.specialOrthogonalGroup (Fin n) ℝ → Matrix.specialOrthogonalGroup (Fin n) ℝ → Prop) :=
  fun h => Relations.Ne.not_incomparable (S := Matrix.specialOrthogonalGroup (Fin 2) ℝ) (h 2)

theorem trichotomous :
    ¬ ∀ (n : ℕ) [NeZero n], Endorelation.Trichotomous ((· ≠ ·) : Matrix.specialOrthogonalGroup (Fin n) ℝ → Matrix.specialOrthogonalGroup (Fin n) ℝ → Prop) :=
  fun h => Relations.Ne.not_trichotomous (S := Matrix.specialOrthogonalGroup (Fin 2) ℝ) (h 2)

theorem ferrers :
    ¬ ∀ (n : ℕ) [NeZero n], Endorelation.Ferrers ((· ≠ ·) : Matrix.specialOrthogonalGroup (Fin n) ℝ → Matrix.specialOrthogonalGroup (Fin n) ℝ → Prop) :=
  fun h => Relations.Ne.not_ferrers (S := Matrix.specialOrthogonalGroup (Fin 2) ℝ) (h 2)

theorem semitransitive :
    ¬ ∀ (n : ℕ) [NeZero n], Endorelation.Semitransitive ((· ≠ ·) : Matrix.specialOrthogonalGroup (Fin n) ℝ → Matrix.specialOrthogonalGroup (Fin n) ℝ → Prop) :=
  fun h => Relations.Ne.not_semitransitive (S := Matrix.specialOrthogonalGroup (Fin 2) ℝ) (h 2)

theorem has_increasing_pair :
    ∀ (n : ℕ) [NeZero n], ¬ Endorelation.HasIncreasingPair ((· ≠ ·) : Matrix.specialOrthogonalGroup (Fin n) ℝ → Matrix.specialOrthogonalGroup (Fin n) ℝ → Prop) :=
  fun n _ => Relations.Ne.not_has_increasing_pair

theorem has_least :
    ∀ (n : ℕ) [NeZero n], ¬ Endorelation.HasLeast ((· ≠ ·) : Matrix.specialOrthogonalGroup (Fin n) ℝ → Matrix.specialOrthogonalGroup (Fin n) ℝ → Prop) :=
  fun n _ => Relations.Ne.not_has_least

theorem has_greatest :
    ∀ (n : ℕ) [NeZero n], ¬ Endorelation.HasGreatest ((· ≠ ·) : Matrix.specialOrthogonalGroup (Fin n) ℝ → Matrix.specialOrthogonalGroup (Fin n) ℝ → Prop) :=
  fun n _ => Relations.Ne.not_has_greatest

theorem subsets_have_least :
    ∀ (n : ℕ) [NeZero n], ¬ Endorelation.SubsetsHaveLeast ((· ≠ ·) : Matrix.specialOrthogonalGroup (Fin n) ℝ → Matrix.specialOrthogonalGroup (Fin n) ℝ → Prop) :=
  fun n _ => Relations.Ne.not_subsets_have_least

theorem set_like :
    ∀ (n : ℕ) [NeZero n], Endorelation.SetLike ((· ≠ ·) : Matrix.specialOrthogonalGroup (Fin n) ℝ → Matrix.specialOrthogonalGroup (Fin n) ℝ → Prop) :=
  fun n _ => Endorelation.setLike _

theorem many_to_many :
    ¬ ∀ (n : ℕ) [NeZero n], Endorelation.ManyToMany ((· ≠ ·) : Matrix.specialOrthogonalGroup (Fin n) ℝ → Matrix.specialOrthogonalGroup (Fin n) ℝ → Prop) :=
  fun h => Relations.Ne.not_many_to_many_of_one (S := Matrix.specialOrthogonalGroup (Fin 1) ℝ) (h 1)

theorem locally_finite :
    ¬ ∀ (n : ℕ) [NeZero n], Endorelation.LocallyFinite ((· ≠ ·) : Matrix.specialOrthogonalGroup (Fin n) ℝ → Matrix.specialOrthogonalGroup (Fin n) ℝ → Prop) :=
  fun h => Between.ne (S := Matrix.specialOrthogonalGroup (Fin 2) ℝ) (h 2)

end endorelation.special_orthogonal.ne
