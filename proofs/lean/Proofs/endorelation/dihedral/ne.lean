import Mathlib.GroupTheory.SpecificGroups.Dihedral
import Odbas.Between
import Odbas.Relations
import Odbas.Sizes

/-! (D₂ₙ, ≠) -/

namespace endorelation.dihedral.ne
open Odbas

private theorem pair : (.r 0 : DihedralGroup 1) ≠ .sr 0 := by decide
private theorem two : ∀ x : DihedralGroup 1, x = (.r 0 : DihedralGroup 1) ∨ x = .sr 0 := by decide
private instance : Relations.Three (DihedralGroup 3) := ⟨⟨.r 0, .r 1, .r 2, by decide⟩⟩

theorem universal :
    ∀ (n : ℕ) [NeZero n], ¬ Endorelation.Universal ((· ≠ ·) : DihedralGroup n → DihedralGroup n → Prop) :=
  fun n _ => Relations.Ne.not_universal

theorem empty :
    ∀ (n : ℕ) [NeZero n], ¬ Endorelation.Empty ((· ≠ ·) : DihedralGroup n → DihedralGroup n → Prop) :=
  fun n _ => Relations.Ne.not_empty

theorem identity :
    ∀ (n : ℕ) [NeZero n], ¬ Endorelation.Identity ((· ≠ ·) : DihedralGroup n → DihedralGroup n → Prop) :=
  fun n _ => Relations.Ne.not_identity

theorem anti_identity :
    ∀ (n : ℕ) [NeZero n], Endorelation.AntiIdentity ((· ≠ ·) : DihedralGroup n → DihedralGroup n → Prop) :=
  fun n _ => Relations.Ne.anti_identity

theorem reflexive :
    ∀ (n : ℕ) [NeZero n], ¬ Endorelation.Reflexive ((· ≠ ·) : DihedralGroup n → DihedralGroup n → Prop) :=
  fun n _ => Relations.Ne.not_reflexive

theorem anti_reflexive :
    ∀ (n : ℕ) [NeZero n], Endorelation.AntiReflexive ((· ≠ ·) : DihedralGroup n → DihedralGroup n → Prop) :=
  fun n _ => Relations.Ne.anti_reflexive

theorem coreflexive :
    ∀ (n : ℕ) [NeZero n], ¬ Endorelation.Coreflexive ((· ≠ ·) : DihedralGroup n → DihedralGroup n → Prop) :=
  fun n _ => Relations.Ne.not_coreflexive

theorem anti_coreflexive :
    ∀ (n : ℕ) [NeZero n], Endorelation.AntiCoreflexive ((· ≠ ·) : DihedralGroup n → DihedralGroup n → Prop) :=
  fun n _ => Relations.Ne.anti_coreflexive

theorem left_quasi_reflexive :
    ∀ (n : ℕ) [NeZero n], ¬ Endorelation.LeftQuasiReflexive ((· ≠ ·) : DihedralGroup n → DihedralGroup n → Prop) :=
  fun n _ => Relations.Ne.not_left_quasi_reflexive

theorem right_quasi_reflexive :
    ∀ (n : ℕ) [NeZero n], ¬ Endorelation.RightQuasiReflexive ((· ≠ ·) : DihedralGroup n → DihedralGroup n → Prop) :=
  fun n _ => Relations.Ne.not_right_quasi_reflexive

theorem symmetric :
    ∀ (n : ℕ) [NeZero n], Endorelation.Symmetric ((· ≠ ·) : DihedralGroup n → DihedralGroup n → Prop) :=
  fun n _ => Relations.Ne.symmetric

theorem asymmetric :
    ∀ (n : ℕ) [NeZero n], ¬ Endorelation.Asymmetric ((· ≠ ·) : DihedralGroup n → DihedralGroup n → Prop) :=
  fun n _ => Relations.Ne.not_asymmetric

theorem anti_symmetric :
    ∀ (n : ℕ) [NeZero n], ¬ Endorelation.AntiSymmetric ((· ≠ ·) : DihedralGroup n → DihedralGroup n → Prop) :=
  fun n _ => Relations.Ne.not_anti_symmetric

theorem anti_asymmetric :
    ∀ (n : ℕ) [NeZero n], Endorelation.AntiAsymmetric ((· ≠ ·) : DihedralGroup n → DihedralGroup n → Prop) :=
  fun n _ => Relations.Ne.anti_asymmetric

theorem transitive :
    ∀ (n : ℕ) [NeZero n], ¬ Endorelation.Transitive ((· ≠ ·) : DihedralGroup n → DihedralGroup n → Prop) :=
  fun n _ => Relations.Ne.not_transitive

theorem anti_transitive :
    ¬ ∀ (n : ℕ) [NeZero n], Endorelation.AntiTransitive ((· ≠ ·) : DihedralGroup n → DihedralGroup n → Prop) :=
  fun h => Relations.Ne.not_anti_transitive (S := DihedralGroup 3) (h 3)

theorem cotransitive :
    ∀ (n : ℕ) [NeZero n], Endorelation.Cotransitive ((· ≠ ·) : DihedralGroup n → DihedralGroup n → Prop) :=
  fun n _ => Relations.Ne.cotransitive

theorem quasi_transitive :
    ∀ (n : ℕ) [NeZero n], Endorelation.QuasiTransitive ((· ≠ ·) : DihedralGroup n → DihedralGroup n → Prop) :=
  fun n _ => Relations.Ne.quasi_transitive

theorem transitivity_of_incomparability :
    ∀ (n : ℕ) [NeZero n], Endorelation.TransitivityOfIncomparability ((· ≠ ·) : DihedralGroup n → DihedralGroup n → Prop) :=
  fun n _ => Relations.Ne.transitivity_of_incomparability

theorem well_founded :
    ∀ (n : ℕ) [NeZero n], ¬ Endorelation.WellFounded ((· ≠ ·) : DihedralGroup n → DihedralGroup n → Prop) :=
  fun n _ => Relations.Ne.not_well_founded

theorem left_total :
    ∀ (n : ℕ) [NeZero n], Endorelation.LeftTotal ((· ≠ ·) : DihedralGroup n → DihedralGroup n → Prop) :=
  fun n _ => Relations.Ne.left_total

theorem right_total :
    ∀ (n : ℕ) [NeZero n], Endorelation.RightTotal ((· ≠ ·) : DihedralGroup n → DihedralGroup n → Prop) :=
  fun n _ => Relations.Ne.right_total

theorem left_unique :
    ¬ ∀ (n : ℕ) [NeZero n], Endorelation.LeftUnique ((· ≠ ·) : DihedralGroup n → DihedralGroup n → Prop) :=
  fun h => Relations.Ne.not_left_unique (S := DihedralGroup 3) (h 3)

theorem right_unique :
    ¬ ∀ (n : ℕ) [NeZero n], Endorelation.RightUnique ((· ≠ ·) : DihedralGroup n → DihedralGroup n → Prop) :=
  fun h => Relations.Ne.not_right_unique (S := DihedralGroup 3) (h 3)

theorem left_euclidean :
    ∀ (n : ℕ) [NeZero n], ¬ Endorelation.LeftEuclidean ((· ≠ ·) : DihedralGroup n → DihedralGroup n → Prop) :=
  fun n _ => Relations.Ne.not_left_euclidean

theorem right_euclidean :
    ∀ (n : ℕ) [NeZero n], ¬ Endorelation.RightEuclidean ((· ≠ ·) : DihedralGroup n → DihedralGroup n → Prop) :=
  fun n _ => Relations.Ne.not_right_euclidean

theorem downward_directed :
    ¬ ∀ (n : ℕ) [NeZero n], Endorelation.DownwardDirected ((· ≠ ·) : DihedralGroup n → DihedralGroup n → Prop) :=
  fun h => Relations.Ne.not_downward_directed_of_two pair two (h 1)

theorem upward_directed :
    ¬ ∀ (n : ℕ) [NeZero n], Endorelation.UpwardDirected ((· ≠ ·) : DihedralGroup n → DihedralGroup n → Prop) :=
  fun h => Relations.Ne.not_upward_directed_of_two pair two (h 1)

theorem difunctional :
    ¬ ∀ (n : ℕ) [NeZero n], Endorelation.Difunctional ((· ≠ ·) : DihedralGroup n → DihedralGroup n → Prop) :=
  fun h => Relations.Ne.not_difunctional (S := DihedralGroup 3) (h 3)

theorem dense :
    ¬ ∀ (n : ℕ) [NeZero n], Endorelation.Dense ((· ≠ ·) : DihedralGroup n → DihedralGroup n → Prop) :=
  fun h => Relations.Ne.not_dense_of_two pair two (h 1)

theorem complete :
    ∀ (n : ℕ) [NeZero n], Endorelation.Complete ((· ≠ ·) : DihedralGroup n → DihedralGroup n → Prop) :=
  fun n _ => Relations.Ne.complete

theorem comparable :
    ∀ (n : ℕ) [NeZero n], ¬ Endorelation.Comparable ((· ≠ ·) : DihedralGroup n → DihedralGroup n → Prop) :=
  fun n _ => Relations.Ne.not_comparable

theorem incomparable :
    ∀ (n : ℕ) [NeZero n], ¬ Endorelation.Incomparable ((· ≠ ·) : DihedralGroup n → DihedralGroup n → Prop) :=
  fun n _ => Relations.Ne.not_incomparable

theorem trichotomous :
    ∀ (n : ℕ) [NeZero n], ¬ Endorelation.Trichotomous ((· ≠ ·) : DihedralGroup n → DihedralGroup n → Prop) :=
  fun n _ => Relations.Ne.not_trichotomous

theorem ferrers :
    ∀ (n : ℕ) [NeZero n], ¬ Endorelation.Ferrers ((· ≠ ·) : DihedralGroup n → DihedralGroup n → Prop) :=
  fun n _ => Relations.Ne.not_ferrers

theorem semitransitive :
    ∀ (n : ℕ) [NeZero n], ¬ Endorelation.Semitransitive ((· ≠ ·) : DihedralGroup n → DihedralGroup n → Prop) :=
  fun n _ => Relations.Ne.not_semitransitive

theorem has_increasing_pair :
    ∀ (n : ℕ) [NeZero n], ¬ Endorelation.HasIncreasingPair ((· ≠ ·) : DihedralGroup n → DihedralGroup n → Prop) :=
  fun n _ => Relations.Ne.not_has_increasing_pair

theorem has_least :
    ∀ (n : ℕ) [NeZero n], ¬ Endorelation.HasLeast ((· ≠ ·) : DihedralGroup n → DihedralGroup n → Prop) :=
  fun n _ => Relations.Ne.not_has_least

theorem has_greatest :
    ∀ (n : ℕ) [NeZero n], ¬ Endorelation.HasGreatest ((· ≠ ·) : DihedralGroup n → DihedralGroup n → Prop) :=
  fun n _ => Relations.Ne.not_has_greatest

theorem subsets_have_least :
    ∀ (n : ℕ) [NeZero n], ¬ Endorelation.SubsetsHaveLeast ((· ≠ ·) : DihedralGroup n → DihedralGroup n → Prop) :=
  fun n _ => Relations.Ne.not_subsets_have_least

theorem set_like :
    ∀ (n : ℕ) [NeZero n], Endorelation.SetLike ((· ≠ ·) : DihedralGroup n → DihedralGroup n → Prop) :=
  fun n _ => Endorelation.setLike _

theorem many_to_many :
    ¬ ∀ (n : ℕ) [NeZero n], Endorelation.ManyToMany ((· ≠ ·) : DihedralGroup n → DihedralGroup n → Prop) :=
  fun h => Relations.Ne.not_many_to_many_of_two two (h 1)

theorem locally_finite :
    ∀ (n : ℕ) [NeZero n], Endorelation.LocallyFinite ((· ≠ ·) : DihedralGroup n → DihedralGroup n → Prop) :=
  fun n _ => Between.finite

end endorelation.dihedral.ne
