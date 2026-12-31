import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.Tactic.NormNum
import Odbas.Relations
import Odbas.Sizes

/-! (GL(n,ℝ), =) -/

namespace endorelation.general_linear.eq
open Odbas

theorem universal :
    ∀ (n : ℕ) [NeZero n], ¬ Endorelation.Universal ((· = ·) : Matrix.GeneralLinearGroup (Fin n) ℝ → Matrix.GeneralLinearGroup (Fin n) ℝ → Prop) :=
  fun n _ => Relations.Eq.not_universal

theorem empty :
    ∀ (n : ℕ) [NeZero n], ¬ Endorelation.Empty ((· = ·) : Matrix.GeneralLinearGroup (Fin n) ℝ → Matrix.GeneralLinearGroup (Fin n) ℝ → Prop) :=
  fun n _ => Relations.Eq.not_empty

theorem identity :
    ∀ (n : ℕ) [NeZero n], Endorelation.Identity ((· = ·) : Matrix.GeneralLinearGroup (Fin n) ℝ → Matrix.GeneralLinearGroup (Fin n) ℝ → Prop) :=
  fun n _ => Relations.Eq.identity

theorem anti_identity :
    ∀ (n : ℕ) [NeZero n], ¬ Endorelation.AntiIdentity ((· = ·) : Matrix.GeneralLinearGroup (Fin n) ℝ → Matrix.GeneralLinearGroup (Fin n) ℝ → Prop) :=
  fun n _ => Relations.Eq.not_anti_identity

theorem reflexive :
    ∀ (n : ℕ) [NeZero n], Endorelation.Reflexive ((· = ·) : Matrix.GeneralLinearGroup (Fin n) ℝ → Matrix.GeneralLinearGroup (Fin n) ℝ → Prop) :=
  fun n _ => Relations.Eq.reflexive

theorem anti_reflexive :
    ∀ (n : ℕ) [NeZero n], ¬ Endorelation.AntiReflexive ((· = ·) : Matrix.GeneralLinearGroup (Fin n) ℝ → Matrix.GeneralLinearGroup (Fin n) ℝ → Prop) :=
  fun n _ => Relations.Eq.not_anti_reflexive

theorem coreflexive :
    ∀ (n : ℕ) [NeZero n], Endorelation.Coreflexive ((· = ·) : Matrix.GeneralLinearGroup (Fin n) ℝ → Matrix.GeneralLinearGroup (Fin n) ℝ → Prop) :=
  fun n _ => Relations.Eq.coreflexive

theorem anti_coreflexive :
    ∀ (n : ℕ) [NeZero n], ¬ Endorelation.AntiCoreflexive ((· = ·) : Matrix.GeneralLinearGroup (Fin n) ℝ → Matrix.GeneralLinearGroup (Fin n) ℝ → Prop) :=
  fun n _ => Relations.Eq.not_anti_coreflexive

theorem left_quasi_reflexive :
    ∀ (n : ℕ) [NeZero n], Endorelation.LeftQuasiReflexive ((· = ·) : Matrix.GeneralLinearGroup (Fin n) ℝ → Matrix.GeneralLinearGroup (Fin n) ℝ → Prop) :=
  fun n _ => Relations.Eq.left_quasi_reflexive

theorem right_quasi_reflexive :
    ∀ (n : ℕ) [NeZero n], Endorelation.RightQuasiReflexive ((· = ·) : Matrix.GeneralLinearGroup (Fin n) ℝ → Matrix.GeneralLinearGroup (Fin n) ℝ → Prop) :=
  fun n _ => Relations.Eq.right_quasi_reflexive

theorem symmetric :
    ∀ (n : ℕ) [NeZero n], Endorelation.Symmetric ((· = ·) : Matrix.GeneralLinearGroup (Fin n) ℝ → Matrix.GeneralLinearGroup (Fin n) ℝ → Prop) :=
  fun n _ => Relations.Eq.symmetric

theorem asymmetric :
    ∀ (n : ℕ) [NeZero n], ¬ Endorelation.Asymmetric ((· = ·) : Matrix.GeneralLinearGroup (Fin n) ℝ → Matrix.GeneralLinearGroup (Fin n) ℝ → Prop) :=
  fun n _ => Relations.Eq.not_asymmetric

theorem anti_symmetric :
    ∀ (n : ℕ) [NeZero n], Endorelation.AntiSymmetric ((· = ·) : Matrix.GeneralLinearGroup (Fin n) ℝ → Matrix.GeneralLinearGroup (Fin n) ℝ → Prop) :=
  fun n _ => Relations.Eq.anti_symmetric

theorem anti_asymmetric :
    ∀ (n : ℕ) [NeZero n], ¬ Endorelation.AntiAsymmetric ((· = ·) : Matrix.GeneralLinearGroup (Fin n) ℝ → Matrix.GeneralLinearGroup (Fin n) ℝ → Prop) :=
  fun n _ => Relations.Eq.not_anti_asymmetric

theorem transitive :
    ∀ (n : ℕ) [NeZero n], Endorelation.Transitive ((· = ·) : Matrix.GeneralLinearGroup (Fin n) ℝ → Matrix.GeneralLinearGroup (Fin n) ℝ → Prop) :=
  fun n _ => Relations.Eq.transitive

theorem anti_transitive :
    ∀ (n : ℕ) [NeZero n], ¬ Endorelation.AntiTransitive ((· = ·) : Matrix.GeneralLinearGroup (Fin n) ℝ → Matrix.GeneralLinearGroup (Fin n) ℝ → Prop) :=
  fun n _ => Relations.Eq.not_anti_transitive

theorem cotransitive :
    ∀ (n : ℕ) [NeZero n], ¬ Endorelation.Cotransitive ((· = ·) : Matrix.GeneralLinearGroup (Fin n) ℝ → Matrix.GeneralLinearGroup (Fin n) ℝ → Prop) :=
  fun n _ => Relations.Eq.not_cotransitive

theorem quasi_transitive :
    ∀ (n : ℕ) [NeZero n], Endorelation.QuasiTransitive ((· = ·) : Matrix.GeneralLinearGroup (Fin n) ℝ → Matrix.GeneralLinearGroup (Fin n) ℝ → Prop) :=
  fun n _ => Relations.Eq.quasi_transitive

theorem transitivity_of_incomparability :
    ∀ (n : ℕ) [NeZero n], ¬ Endorelation.TransitivityOfIncomparability ((· = ·) : Matrix.GeneralLinearGroup (Fin n) ℝ → Matrix.GeneralLinearGroup (Fin n) ℝ → Prop) :=
  fun n _ => Relations.Eq.not_transitivity_of_incomparability

theorem well_founded :
    ∀ (n : ℕ) [NeZero n], ¬ Endorelation.WellFounded ((· = ·) : Matrix.GeneralLinearGroup (Fin n) ℝ → Matrix.GeneralLinearGroup (Fin n) ℝ → Prop) :=
  fun n _ => Relations.Eq.not_well_founded

theorem left_total :
    ∀ (n : ℕ) [NeZero n], Endorelation.LeftTotal ((· = ·) : Matrix.GeneralLinearGroup (Fin n) ℝ → Matrix.GeneralLinearGroup (Fin n) ℝ → Prop) :=
  fun n _ => Relations.Eq.left_total

theorem right_total :
    ∀ (n : ℕ) [NeZero n], Endorelation.RightTotal ((· = ·) : Matrix.GeneralLinearGroup (Fin n) ℝ → Matrix.GeneralLinearGroup (Fin n) ℝ → Prop) :=
  fun n _ => Relations.Eq.right_total

theorem left_unique :
    ∀ (n : ℕ) [NeZero n], Endorelation.LeftUnique ((· = ·) : Matrix.GeneralLinearGroup (Fin n) ℝ → Matrix.GeneralLinearGroup (Fin n) ℝ → Prop) :=
  fun n _ => Relations.Eq.left_unique

theorem right_unique :
    ∀ (n : ℕ) [NeZero n], Endorelation.RightUnique ((· = ·) : Matrix.GeneralLinearGroup (Fin n) ℝ → Matrix.GeneralLinearGroup (Fin n) ℝ → Prop) :=
  fun n _ => Relations.Eq.right_unique

theorem left_euclidean :
    ∀ (n : ℕ) [NeZero n], Endorelation.LeftEuclidean ((· = ·) : Matrix.GeneralLinearGroup (Fin n) ℝ → Matrix.GeneralLinearGroup (Fin n) ℝ → Prop) :=
  fun n _ => Relations.Eq.left_euclidean

theorem right_euclidean :
    ∀ (n : ℕ) [NeZero n], Endorelation.RightEuclidean ((· = ·) : Matrix.GeneralLinearGroup (Fin n) ℝ → Matrix.GeneralLinearGroup (Fin n) ℝ → Prop) :=
  fun n _ => Relations.Eq.right_euclidean

theorem downward_directed :
    ∀ (n : ℕ) [NeZero n], ¬ Endorelation.DownwardDirected ((· = ·) : Matrix.GeneralLinearGroup (Fin n) ℝ → Matrix.GeneralLinearGroup (Fin n) ℝ → Prop) :=
  fun n _ => Relations.Eq.not_downward_directed

theorem upward_directed :
    ∀ (n : ℕ) [NeZero n], ¬ Endorelation.UpwardDirected ((· = ·) : Matrix.GeneralLinearGroup (Fin n) ℝ → Matrix.GeneralLinearGroup (Fin n) ℝ → Prop) :=
  fun n _ => Relations.Eq.not_upward_directed

theorem difunctional :
    ∀ (n : ℕ) [NeZero n], Endorelation.Difunctional ((· = ·) : Matrix.GeneralLinearGroup (Fin n) ℝ → Matrix.GeneralLinearGroup (Fin n) ℝ → Prop) :=
  fun n _ => Relations.Eq.difunctional

theorem dense :
    ∀ (n : ℕ) [NeZero n], Endorelation.Dense ((· = ·) : Matrix.GeneralLinearGroup (Fin n) ℝ → Matrix.GeneralLinearGroup (Fin n) ℝ → Prop) :=
  fun n _ => Relations.Eq.dense

theorem complete :
    ∀ (n : ℕ) [NeZero n], ¬ Endorelation.Complete ((· = ·) : Matrix.GeneralLinearGroup (Fin n) ℝ → Matrix.GeneralLinearGroup (Fin n) ℝ → Prop) :=
  fun n _ => Relations.Eq.not_complete

theorem comparable :
    ∀ (n : ℕ) [NeZero n], ¬ Endorelation.Comparable ((· = ·) : Matrix.GeneralLinearGroup (Fin n) ℝ → Matrix.GeneralLinearGroup (Fin n) ℝ → Prop) :=
  fun n _ => Relations.Eq.not_comparable

theorem incomparable :
    ∀ (n : ℕ) [NeZero n], ¬ Endorelation.Incomparable ((· = ·) : Matrix.GeneralLinearGroup (Fin n) ℝ → Matrix.GeneralLinearGroup (Fin n) ℝ → Prop) :=
  fun n _ => Relations.Eq.not_incomparable

theorem trichotomous :
    ∀ (n : ℕ) [NeZero n], ¬ Endorelation.Trichotomous ((· = ·) : Matrix.GeneralLinearGroup (Fin n) ℝ → Matrix.GeneralLinearGroup (Fin n) ℝ → Prop) :=
  fun n _ => Relations.Eq.not_trichotomous

theorem ferrers :
    ∀ (n : ℕ) [NeZero n], ¬ Endorelation.Ferrers ((· = ·) : Matrix.GeneralLinearGroup (Fin n) ℝ → Matrix.GeneralLinearGroup (Fin n) ℝ → Prop) :=
  fun n _ => Relations.Eq.not_ferrers

theorem semitransitive :
    ∀ (n : ℕ) [NeZero n], ¬ Endorelation.Semitransitive ((· = ·) : Matrix.GeneralLinearGroup (Fin n) ℝ → Matrix.GeneralLinearGroup (Fin n) ℝ → Prop) :=
  fun n _ => Relations.Eq.not_semitransitive

theorem has_increasing_pair :
    ∀ (n : ℕ) [NeZero n], ¬ Endorelation.HasIncreasingPair ((· = ·) : Matrix.GeneralLinearGroup (Fin n) ℝ → Matrix.GeneralLinearGroup (Fin n) ℝ → Prop) :=
  fun n _ => Relations.Eq.not_has_increasing_pair

theorem has_least :
    ∀ (n : ℕ) [NeZero n], ¬ Endorelation.HasLeast ((· = ·) : Matrix.GeneralLinearGroup (Fin n) ℝ → Matrix.GeneralLinearGroup (Fin n) ℝ → Prop) :=
  fun n _ => Relations.Eq.not_has_least

theorem has_greatest :
    ∀ (n : ℕ) [NeZero n], ¬ Endorelation.HasGreatest ((· = ·) : Matrix.GeneralLinearGroup (Fin n) ℝ → Matrix.GeneralLinearGroup (Fin n) ℝ → Prop) :=
  fun n _ => Relations.Eq.not_has_greatest

theorem subsets_have_least :
    ∀ (n : ℕ) [NeZero n], ¬ Endorelation.SubsetsHaveLeast ((· = ·) : Matrix.GeneralLinearGroup (Fin n) ℝ → Matrix.GeneralLinearGroup (Fin n) ℝ → Prop) :=
  fun n _ => Relations.Eq.not_subsets_have_least

theorem set_like :
    ∀ (n : ℕ) [NeZero n], Endorelation.SetLike ((· = ·) : Matrix.GeneralLinearGroup (Fin n) ℝ → Matrix.GeneralLinearGroup (Fin n) ℝ → Prop) :=
  fun n _ => Endorelation.setLike _

end endorelation.general_linear.eq
