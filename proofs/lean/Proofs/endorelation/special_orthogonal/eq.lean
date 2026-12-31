import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Tactic.NormNum
import Odbas.Relations
import Odbas.Sizes

/-! (SO(n), =) -/

namespace endorelation.special_orthogonal.eq
open Odbas

theorem universal :
    ¬ ∀ (n : ℕ) [NeZero n], Endorelation.Universal ((· = ·) : Matrix.specialOrthogonalGroup (Fin n) ℝ → Matrix.specialOrthogonalGroup (Fin n) ℝ → Prop) :=
  fun h => Relations.Eq.not_universal (S := Matrix.specialOrthogonalGroup (Fin 2) ℝ) (h 2)

theorem empty :
    ∀ (n : ℕ) [NeZero n], ¬ Endorelation.Empty ((· = ·) : Matrix.specialOrthogonalGroup (Fin n) ℝ → Matrix.specialOrthogonalGroup (Fin n) ℝ → Prop) :=
  fun n _ => Relations.Eq.not_empty

theorem identity :
    ∀ (n : ℕ) [NeZero n], Endorelation.Identity ((· = ·) : Matrix.specialOrthogonalGroup (Fin n) ℝ → Matrix.specialOrthogonalGroup (Fin n) ℝ → Prop) :=
  fun n _ => Relations.Eq.identity

theorem anti_identity :
    ∀ (n : ℕ) [NeZero n], ¬ Endorelation.AntiIdentity ((· = ·) : Matrix.specialOrthogonalGroup (Fin n) ℝ → Matrix.specialOrthogonalGroup (Fin n) ℝ → Prop) :=
  fun n _ => Relations.Eq.not_anti_identity

theorem reflexive :
    ∀ (n : ℕ) [NeZero n], Endorelation.Reflexive ((· = ·) : Matrix.specialOrthogonalGroup (Fin n) ℝ → Matrix.specialOrthogonalGroup (Fin n) ℝ → Prop) :=
  fun n _ => Relations.Eq.reflexive

theorem anti_reflexive :
    ∀ (n : ℕ) [NeZero n], ¬ Endorelation.AntiReflexive ((· = ·) : Matrix.specialOrthogonalGroup (Fin n) ℝ → Matrix.specialOrthogonalGroup (Fin n) ℝ → Prop) :=
  fun n _ => Relations.Eq.not_anti_reflexive

theorem coreflexive :
    ∀ (n : ℕ) [NeZero n], Endorelation.Coreflexive ((· = ·) : Matrix.specialOrthogonalGroup (Fin n) ℝ → Matrix.specialOrthogonalGroup (Fin n) ℝ → Prop) :=
  fun n _ => Relations.Eq.coreflexive

theorem anti_coreflexive :
    ∀ (n : ℕ) [NeZero n], ¬ Endorelation.AntiCoreflexive ((· = ·) : Matrix.specialOrthogonalGroup (Fin n) ℝ → Matrix.specialOrthogonalGroup (Fin n) ℝ → Prop) :=
  fun n _ => Relations.Eq.not_anti_coreflexive

theorem left_quasi_reflexive :
    ∀ (n : ℕ) [NeZero n], Endorelation.LeftQuasiReflexive ((· = ·) : Matrix.specialOrthogonalGroup (Fin n) ℝ → Matrix.specialOrthogonalGroup (Fin n) ℝ → Prop) :=
  fun n _ => Relations.Eq.left_quasi_reflexive

theorem right_quasi_reflexive :
    ∀ (n : ℕ) [NeZero n], Endorelation.RightQuasiReflexive ((· = ·) : Matrix.specialOrthogonalGroup (Fin n) ℝ → Matrix.specialOrthogonalGroup (Fin n) ℝ → Prop) :=
  fun n _ => Relations.Eq.right_quasi_reflexive

theorem symmetric :
    ∀ (n : ℕ) [NeZero n], Endorelation.Symmetric ((· = ·) : Matrix.specialOrthogonalGroup (Fin n) ℝ → Matrix.specialOrthogonalGroup (Fin n) ℝ → Prop) :=
  fun n _ => Relations.Eq.symmetric

theorem asymmetric :
    ∀ (n : ℕ) [NeZero n], ¬ Endorelation.Asymmetric ((· = ·) : Matrix.specialOrthogonalGroup (Fin n) ℝ → Matrix.specialOrthogonalGroup (Fin n) ℝ → Prop) :=
  fun n _ => Relations.Eq.not_asymmetric

theorem anti_symmetric :
    ∀ (n : ℕ) [NeZero n], Endorelation.AntiSymmetric ((· = ·) : Matrix.specialOrthogonalGroup (Fin n) ℝ → Matrix.specialOrthogonalGroup (Fin n) ℝ → Prop) :=
  fun n _ => Relations.Eq.anti_symmetric

theorem anti_asymmetric :
    ∀ (n : ℕ) [NeZero n], ¬ Endorelation.AntiAsymmetric ((· = ·) : Matrix.specialOrthogonalGroup (Fin n) ℝ → Matrix.specialOrthogonalGroup (Fin n) ℝ → Prop) :=
  fun n _ => Relations.Eq.not_anti_asymmetric

theorem transitive :
    ∀ (n : ℕ) [NeZero n], Endorelation.Transitive ((· = ·) : Matrix.specialOrthogonalGroup (Fin n) ℝ → Matrix.specialOrthogonalGroup (Fin n) ℝ → Prop) :=
  fun n _ => Relations.Eq.transitive

theorem anti_transitive :
    ∀ (n : ℕ) [NeZero n], ¬ Endorelation.AntiTransitive ((· = ·) : Matrix.specialOrthogonalGroup (Fin n) ℝ → Matrix.specialOrthogonalGroup (Fin n) ℝ → Prop) :=
  fun n _ => Relations.Eq.not_anti_transitive

theorem cotransitive :
    ¬ ∀ (n : ℕ) [NeZero n], Endorelation.Cotransitive ((· = ·) : Matrix.specialOrthogonalGroup (Fin n) ℝ → Matrix.specialOrthogonalGroup (Fin n) ℝ → Prop) :=
  fun h => Relations.Eq.not_cotransitive (S := Matrix.specialOrthogonalGroup (Fin 2) ℝ) (h 2)

theorem quasi_transitive :
    ∀ (n : ℕ) [NeZero n], Endorelation.QuasiTransitive ((· = ·) : Matrix.specialOrthogonalGroup (Fin n) ℝ → Matrix.specialOrthogonalGroup (Fin n) ℝ → Prop) :=
  fun n _ => Relations.Eq.quasi_transitive

theorem transitivity_of_incomparability :
    ¬ ∀ (n : ℕ) [NeZero n], Endorelation.TransitivityOfIncomparability ((· = ·) : Matrix.specialOrthogonalGroup (Fin n) ℝ → Matrix.specialOrthogonalGroup (Fin n) ℝ → Prop) :=
  fun h => Relations.Eq.not_transitivity_of_incomparability (S := Matrix.specialOrthogonalGroup (Fin 2) ℝ) (h 2)

theorem well_founded :
    ∀ (n : ℕ) [NeZero n], ¬ Endorelation.WellFounded ((· = ·) : Matrix.specialOrthogonalGroup (Fin n) ℝ → Matrix.specialOrthogonalGroup (Fin n) ℝ → Prop) :=
  fun n _ => Relations.Eq.not_well_founded

theorem left_total :
    ∀ (n : ℕ) [NeZero n], Endorelation.LeftTotal ((· = ·) : Matrix.specialOrthogonalGroup (Fin n) ℝ → Matrix.specialOrthogonalGroup (Fin n) ℝ → Prop) :=
  fun n _ => Relations.Eq.left_total

theorem right_total :
    ∀ (n : ℕ) [NeZero n], Endorelation.RightTotal ((· = ·) : Matrix.specialOrthogonalGroup (Fin n) ℝ → Matrix.specialOrthogonalGroup (Fin n) ℝ → Prop) :=
  fun n _ => Relations.Eq.right_total

theorem left_unique :
    ∀ (n : ℕ) [NeZero n], Endorelation.LeftUnique ((· = ·) : Matrix.specialOrthogonalGroup (Fin n) ℝ → Matrix.specialOrthogonalGroup (Fin n) ℝ → Prop) :=
  fun n _ => Relations.Eq.left_unique

theorem right_unique :
    ∀ (n : ℕ) [NeZero n], Endorelation.RightUnique ((· = ·) : Matrix.specialOrthogonalGroup (Fin n) ℝ → Matrix.specialOrthogonalGroup (Fin n) ℝ → Prop) :=
  fun n _ => Relations.Eq.right_unique

theorem left_euclidean :
    ∀ (n : ℕ) [NeZero n], Endorelation.LeftEuclidean ((· = ·) : Matrix.specialOrthogonalGroup (Fin n) ℝ → Matrix.specialOrthogonalGroup (Fin n) ℝ → Prop) :=
  fun n _ => Relations.Eq.left_euclidean

theorem right_euclidean :
    ∀ (n : ℕ) [NeZero n], Endorelation.RightEuclidean ((· = ·) : Matrix.specialOrthogonalGroup (Fin n) ℝ → Matrix.specialOrthogonalGroup (Fin n) ℝ → Prop) :=
  fun n _ => Relations.Eq.right_euclidean

theorem downward_directed :
    ¬ ∀ (n : ℕ) [NeZero n], Endorelation.DownwardDirected ((· = ·) : Matrix.specialOrthogonalGroup (Fin n) ℝ → Matrix.specialOrthogonalGroup (Fin n) ℝ → Prop) :=
  fun h => Relations.Eq.not_downward_directed (S := Matrix.specialOrthogonalGroup (Fin 2) ℝ) (h 2)

theorem upward_directed :
    ¬ ∀ (n : ℕ) [NeZero n], Endorelation.UpwardDirected ((· = ·) : Matrix.specialOrthogonalGroup (Fin n) ℝ → Matrix.specialOrthogonalGroup (Fin n) ℝ → Prop) :=
  fun h => Relations.Eq.not_upward_directed (S := Matrix.specialOrthogonalGroup (Fin 2) ℝ) (h 2)

theorem difunctional :
    ∀ (n : ℕ) [NeZero n], Endorelation.Difunctional ((· = ·) : Matrix.specialOrthogonalGroup (Fin n) ℝ → Matrix.specialOrthogonalGroup (Fin n) ℝ → Prop) :=
  fun n _ => Relations.Eq.difunctional

theorem dense :
    ∀ (n : ℕ) [NeZero n], Endorelation.Dense ((· = ·) : Matrix.specialOrthogonalGroup (Fin n) ℝ → Matrix.specialOrthogonalGroup (Fin n) ℝ → Prop) :=
  fun n _ => Relations.Eq.dense

theorem complete :
    ¬ ∀ (n : ℕ) [NeZero n], Endorelation.Complete ((· = ·) : Matrix.specialOrthogonalGroup (Fin n) ℝ → Matrix.specialOrthogonalGroup (Fin n) ℝ → Prop) :=
  fun h => Relations.Eq.not_complete (S := Matrix.specialOrthogonalGroup (Fin 2) ℝ) (h 2)

theorem comparable :
    ¬ ∀ (n : ℕ) [NeZero n], Endorelation.Comparable ((· = ·) : Matrix.specialOrthogonalGroup (Fin n) ℝ → Matrix.specialOrthogonalGroup (Fin n) ℝ → Prop) :=
  fun h => Relations.Eq.not_comparable (S := Matrix.specialOrthogonalGroup (Fin 2) ℝ) (h 2)

theorem incomparable :
    ∀ (n : ℕ) [NeZero n], ¬ Endorelation.Incomparable ((· = ·) : Matrix.specialOrthogonalGroup (Fin n) ℝ → Matrix.specialOrthogonalGroup (Fin n) ℝ → Prop) :=
  fun n _ => Relations.Eq.not_incomparable

theorem trichotomous :
    ∀ (n : ℕ) [NeZero n], ¬ Endorelation.Trichotomous ((· = ·) : Matrix.specialOrthogonalGroup (Fin n) ℝ → Matrix.specialOrthogonalGroup (Fin n) ℝ → Prop) :=
  fun n _ => Relations.Eq.not_trichotomous

theorem ferrers :
    ¬ ∀ (n : ℕ) [NeZero n], Endorelation.Ferrers ((· = ·) : Matrix.specialOrthogonalGroup (Fin n) ℝ → Matrix.specialOrthogonalGroup (Fin n) ℝ → Prop) :=
  fun h => Relations.Eq.not_ferrers (S := Matrix.specialOrthogonalGroup (Fin 2) ℝ) (h 2)

theorem semitransitive :
    ¬ ∀ (n : ℕ) [NeZero n], Endorelation.Semitransitive ((· = ·) : Matrix.specialOrthogonalGroup (Fin n) ℝ → Matrix.specialOrthogonalGroup (Fin n) ℝ → Prop) :=
  fun h => Relations.Eq.not_semitransitive (S := Matrix.specialOrthogonalGroup (Fin 2) ℝ) (h 2)

theorem has_increasing_pair :
    ¬ ∀ (n : ℕ) [NeZero n], Endorelation.HasIncreasingPair ((· = ·) : Matrix.specialOrthogonalGroup (Fin n) ℝ → Matrix.specialOrthogonalGroup (Fin n) ℝ → Prop) :=
  fun h => Relations.Eq.not_has_increasing_pair (S := Matrix.specialOrthogonalGroup (Fin 2) ℝ) (h 2)

theorem has_least :
    ¬ ∀ (n : ℕ) [NeZero n], Endorelation.HasLeast ((· = ·) : Matrix.specialOrthogonalGroup (Fin n) ℝ → Matrix.specialOrthogonalGroup (Fin n) ℝ → Prop) :=
  fun h => Relations.Eq.not_has_least (S := Matrix.specialOrthogonalGroup (Fin 2) ℝ) (h 2)

theorem has_greatest :
    ¬ ∀ (n : ℕ) [NeZero n], Endorelation.HasGreatest ((· = ·) : Matrix.specialOrthogonalGroup (Fin n) ℝ → Matrix.specialOrthogonalGroup (Fin n) ℝ → Prop) :=
  fun h => Relations.Eq.not_has_greatest (S := Matrix.specialOrthogonalGroup (Fin 2) ℝ) (h 2)

theorem subsets_have_least :
    ¬ ∀ (n : ℕ) [NeZero n], Endorelation.SubsetsHaveLeast ((· = ·) : Matrix.specialOrthogonalGroup (Fin n) ℝ → Matrix.specialOrthogonalGroup (Fin n) ℝ → Prop) :=
  fun h => Relations.Eq.not_subsets_have_least (S := Matrix.specialOrthogonalGroup (Fin 2) ℝ) (h 2)

theorem set_like :
    ∀ (n : ℕ) [NeZero n], Endorelation.SetLike ((· = ·) : Matrix.specialOrthogonalGroup (Fin n) ℝ → Matrix.specialOrthogonalGroup (Fin n) ℝ → Prop) :=
  fun n _ => Endorelation.setLike _

end endorelation.special_orthogonal.eq
