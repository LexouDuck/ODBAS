import Mathlib.GroupTheory.SpecificGroups.Dihedral
import Odbas.Relations

/-! (D₂ₙ, =) -/

namespace endorelation.dihedral.eq
open Odbas

theorem universal :
    ∀ (n : ℕ) [NeZero n], ¬ Endorelation.Universal ((· = ·) : DihedralGroup n → DihedralGroup n → Prop) :=
  fun n _ => Relations.Eq.not_universal

theorem empty :
    ∀ (n : ℕ) [NeZero n], ¬ Endorelation.Empty ((· = ·) : DihedralGroup n → DihedralGroup n → Prop) :=
  fun n _ => Relations.Eq.not_empty

theorem identity :
    ∀ (n : ℕ) [NeZero n], Endorelation.Identity ((· = ·) : DihedralGroup n → DihedralGroup n → Prop) :=
  fun n _ => Relations.Eq.identity

theorem anti_identity :
    ∀ (n : ℕ) [NeZero n], ¬ Endorelation.AntiIdentity ((· = ·) : DihedralGroup n → DihedralGroup n → Prop) :=
  fun n _ => Relations.Eq.not_anti_identity

theorem reflexive :
    ∀ (n : ℕ) [NeZero n], Endorelation.Reflexive ((· = ·) : DihedralGroup n → DihedralGroup n → Prop) :=
  fun n _ => Relations.Eq.reflexive

theorem anti_reflexive :
    ∀ (n : ℕ) [NeZero n], ¬ Endorelation.AntiReflexive ((· = ·) : DihedralGroup n → DihedralGroup n → Prop) :=
  fun n _ => Relations.Eq.not_anti_reflexive

theorem coreflexive :
    ∀ (n : ℕ) [NeZero n], Endorelation.Coreflexive ((· = ·) : DihedralGroup n → DihedralGroup n → Prop) :=
  fun n _ => Relations.Eq.coreflexive

theorem anti_coreflexive :
    ∀ (n : ℕ) [NeZero n], ¬ Endorelation.AntiCoreflexive ((· = ·) : DihedralGroup n → DihedralGroup n → Prop) :=
  fun n _ => Relations.Eq.not_anti_coreflexive

theorem left_quasi_reflexive :
    ∀ (n : ℕ) [NeZero n], Endorelation.LeftQuasiReflexive ((· = ·) : DihedralGroup n → DihedralGroup n → Prop) :=
  fun n _ => Relations.Eq.left_quasi_reflexive

theorem right_quasi_reflexive :
    ∀ (n : ℕ) [NeZero n], Endorelation.RightQuasiReflexive ((· = ·) : DihedralGroup n → DihedralGroup n → Prop) :=
  fun n _ => Relations.Eq.right_quasi_reflexive

theorem symmetric :
    ∀ (n : ℕ) [NeZero n], Endorelation.Symmetric ((· = ·) : DihedralGroup n → DihedralGroup n → Prop) :=
  fun n _ => Relations.Eq.symmetric

theorem asymmetric :
    ∀ (n : ℕ) [NeZero n], ¬ Endorelation.Asymmetric ((· = ·) : DihedralGroup n → DihedralGroup n → Prop) :=
  fun n _ => Relations.Eq.not_asymmetric

theorem anti_symmetric :
    ∀ (n : ℕ) [NeZero n], Endorelation.AntiSymmetric ((· = ·) : DihedralGroup n → DihedralGroup n → Prop) :=
  fun n _ => Relations.Eq.anti_symmetric

theorem anti_asymmetric :
    ∀ (n : ℕ) [NeZero n], ¬ Endorelation.AntiAsymmetric ((· = ·) : DihedralGroup n → DihedralGroup n → Prop) :=
  fun n _ => Relations.Eq.not_anti_asymmetric

theorem transitive :
    ∀ (n : ℕ) [NeZero n], Endorelation.Transitive ((· = ·) : DihedralGroup n → DihedralGroup n → Prop) :=
  fun n _ => Relations.Eq.transitive

theorem anti_transitive :
    ∀ (n : ℕ) [NeZero n], ¬ Endorelation.AntiTransitive ((· = ·) : DihedralGroup n → DihedralGroup n → Prop) :=
  fun n _ => Relations.Eq.not_anti_transitive

theorem cotransitive :
    ∀ (n : ℕ) [NeZero n], ¬ Endorelation.Cotransitive ((· = ·) : DihedralGroup n → DihedralGroup n → Prop) :=
  fun n _ => Relations.Eq.not_cotransitive

theorem quasi_transitive :
    ∀ (n : ℕ) [NeZero n], Endorelation.QuasiTransitive ((· = ·) : DihedralGroup n → DihedralGroup n → Prop) :=
  fun n _ => Relations.Eq.quasi_transitive

theorem transitivity_of_incomparability :
    ∀ (n : ℕ) [NeZero n], ¬ Endorelation.TransitivityOfIncomparability ((· = ·) : DihedralGroup n → DihedralGroup n → Prop) :=
  fun n _ => Relations.Eq.not_transitivity_of_incomparability

theorem well_founded :
    ∀ (n : ℕ) [NeZero n], ¬ Endorelation.WellFounded ((· = ·) : DihedralGroup n → DihedralGroup n → Prop) :=
  fun n _ => Relations.Eq.not_well_founded

theorem left_total :
    ∀ (n : ℕ) [NeZero n], Endorelation.LeftTotal ((· = ·) : DihedralGroup n → DihedralGroup n → Prop) :=
  fun n _ => Relations.Eq.left_total

theorem right_total :
    ∀ (n : ℕ) [NeZero n], Endorelation.RightTotal ((· = ·) : DihedralGroup n → DihedralGroup n → Prop) :=
  fun n _ => Relations.Eq.right_total

theorem left_unique :
    ∀ (n : ℕ) [NeZero n], Endorelation.LeftUnique ((· = ·) : DihedralGroup n → DihedralGroup n → Prop) :=
  fun n _ => Relations.Eq.left_unique

theorem right_unique :
    ∀ (n : ℕ) [NeZero n], Endorelation.RightUnique ((· = ·) : DihedralGroup n → DihedralGroup n → Prop) :=
  fun n _ => Relations.Eq.right_unique

theorem left_euclidean :
    ∀ (n : ℕ) [NeZero n], Endorelation.LeftEuclidean ((· = ·) : DihedralGroup n → DihedralGroup n → Prop) :=
  fun n _ => Relations.Eq.left_euclidean

theorem right_euclidean :
    ∀ (n : ℕ) [NeZero n], Endorelation.RightEuclidean ((· = ·) : DihedralGroup n → DihedralGroup n → Prop) :=
  fun n _ => Relations.Eq.right_euclidean

theorem downward_directed :
    ∀ (n : ℕ) [NeZero n], ¬ Endorelation.DownwardDirected ((· = ·) : DihedralGroup n → DihedralGroup n → Prop) :=
  fun n _ => Relations.Eq.not_downward_directed

theorem upward_directed :
    ∀ (n : ℕ) [NeZero n], ¬ Endorelation.UpwardDirected ((· = ·) : DihedralGroup n → DihedralGroup n → Prop) :=
  fun n _ => Relations.Eq.not_upward_directed

theorem difunctional :
    ∀ (n : ℕ) [NeZero n], Endorelation.Difunctional ((· = ·) : DihedralGroup n → DihedralGroup n → Prop) :=
  fun n _ => Relations.Eq.difunctional

theorem dense :
    ∀ (n : ℕ) [NeZero n], Endorelation.Dense ((· = ·) : DihedralGroup n → DihedralGroup n → Prop) :=
  fun n _ => Relations.Eq.dense

theorem complete :
    ∀ (n : ℕ) [NeZero n], ¬ Endorelation.Complete ((· = ·) : DihedralGroup n → DihedralGroup n → Prop) :=
  fun n _ => Relations.Eq.not_complete

theorem comparable :
    ∀ (n : ℕ) [NeZero n], ¬ Endorelation.Comparable ((· = ·) : DihedralGroup n → DihedralGroup n → Prop) :=
  fun n _ => Relations.Eq.not_comparable

theorem incomparable :
    ∀ (n : ℕ) [NeZero n], ¬ Endorelation.Incomparable ((· = ·) : DihedralGroup n → DihedralGroup n → Prop) :=
  fun n _ => Relations.Eq.not_incomparable

theorem trichotomous :
    ∀ (n : ℕ) [NeZero n], ¬ Endorelation.Trichotomous ((· = ·) : DihedralGroup n → DihedralGroup n → Prop) :=
  fun n _ => Relations.Eq.not_trichotomous

theorem ferrers :
    ∀ (n : ℕ) [NeZero n], ¬ Endorelation.Ferrers ((· = ·) : DihedralGroup n → DihedralGroup n → Prop) :=
  fun n _ => Relations.Eq.not_ferrers

theorem semitransitive :
    ∀ (n : ℕ) [NeZero n], ¬ Endorelation.Semitransitive ((· = ·) : DihedralGroup n → DihedralGroup n → Prop) :=
  fun n _ => Relations.Eq.not_semitransitive

theorem has_increasing_pair :
    ∀ (n : ℕ) [NeZero n], Endorelation.HasIncreasingPair ((· = ·) : DihedralGroup n → DihedralGroup n → Prop) :=
  fun n _ => Relations.Eq.has_increasing_pair

theorem has_least :
    ∀ (n : ℕ) [NeZero n], ¬ Endorelation.HasLeast ((· = ·) : DihedralGroup n → DihedralGroup n → Prop) :=
  fun n _ => Relations.Eq.not_has_least

theorem has_greatest :
    ∀ (n : ℕ) [NeZero n], ¬ Endorelation.HasGreatest ((· = ·) : DihedralGroup n → DihedralGroup n → Prop) :=
  fun n _ => Relations.Eq.not_has_greatest

theorem subsets_have_least :
    ∀ (n : ℕ) [NeZero n], ¬ Endorelation.SubsetsHaveLeast ((· = ·) : DihedralGroup n → DihedralGroup n → Prop) :=
  fun n _ => Relations.Eq.not_subsets_have_least

theorem set_like :
    ∀ (n : ℕ) [NeZero n], Endorelation.SetLike ((· = ·) : DihedralGroup n → DihedralGroup n → Prop) :=
  fun n _ => Endorelation.setLike _

end endorelation.dihedral.eq
