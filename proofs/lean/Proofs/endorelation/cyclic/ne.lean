import Mathlib.Data.Fintype.Pi
import Mathlib.Data.ZMod.Basic
import Odbas.Between
import Odbas.Relations
import Odbas.Sizes

/-! (Cₙ, ≠) -/

namespace endorelation.cyclic.ne
open Odbas

private theorem pair : (0 : ZMod 2) ≠ 1 := by decide
private theorem two : ∀ x : ZMod 2, x = (0 : ZMod 2) ∨ x = 1 := by decide
private instance : Relations.Three (ZMod 3) := ⟨⟨0, 1, 2, by decide⟩⟩

theorem universal :
    ∀ (n : ℕ) [NeZero n], ¬ Endorelation.Universal ((· ≠ ·) : ZMod n → ZMod n → Prop) :=
  fun n _ => Relations.Ne.not_universal

theorem empty : ¬ ∀ (n : ℕ) [NeZero n], Endorelation.Empty ((· ≠ ·) : ZMod n → ZMod n → Prop) :=
  fun h => Relations.Ne.not_empty (S := ZMod 3) (h 3)

theorem identity :
    ∀ (n : ℕ) [NeZero n], ¬ Endorelation.Identity ((· ≠ ·) : ZMod n → ZMod n → Prop) :=
  fun n _ => Relations.Ne.not_identity

theorem anti_identity :
    ∀ (n : ℕ) [NeZero n], Endorelation.AntiIdentity ((· ≠ ·) : ZMod n → ZMod n → Prop) :=
  fun n _ => Relations.Ne.anti_identity

theorem reflexive :
    ∀ (n : ℕ) [NeZero n], ¬ Endorelation.Reflexive ((· ≠ ·) : ZMod n → ZMod n → Prop) :=
  fun n _ => Relations.Ne.not_reflexive

theorem anti_reflexive :
    ∀ (n : ℕ) [NeZero n], Endorelation.AntiReflexive ((· ≠ ·) : ZMod n → ZMod n → Prop) :=
  fun n _ => Relations.Ne.anti_reflexive

theorem coreflexive :
    ¬ ∀ (n : ℕ) [NeZero n], Endorelation.Coreflexive ((· ≠ ·) : ZMod n → ZMod n → Prop) :=
  fun h => Relations.Ne.not_coreflexive (S := ZMod 3) (h 3)

theorem anti_coreflexive :
    ∀ (n : ℕ) [NeZero n], Endorelation.AntiCoreflexive ((· ≠ ·) : ZMod n → ZMod n → Prop) :=
  fun n _ => Relations.Ne.anti_coreflexive

theorem left_quasi_reflexive :
    ¬ ∀ (n : ℕ) [NeZero n], Endorelation.LeftQuasiReflexive ((· ≠ ·) : ZMod n → ZMod n → Prop) :=
  fun h => Relations.Ne.not_left_quasi_reflexive (S := ZMod 3) (h 3)

theorem right_quasi_reflexive :
    ¬ ∀ (n : ℕ) [NeZero n], Endorelation.RightQuasiReflexive ((· ≠ ·) : ZMod n → ZMod n → Prop) :=
  fun h => Relations.Ne.not_right_quasi_reflexive (S := ZMod 3) (h 3)

theorem symmetric :
    ∀ (n : ℕ) [NeZero n], Endorelation.Symmetric ((· ≠ ·) : ZMod n → ZMod n → Prop) :=
  fun n _ => Relations.Ne.symmetric

theorem asymmetric :
    ¬ ∀ (n : ℕ) [NeZero n], Endorelation.Asymmetric ((· ≠ ·) : ZMod n → ZMod n → Prop) :=
  fun h => Relations.Ne.not_asymmetric (S := ZMod 3) (h 3)

theorem anti_symmetric :
    ¬ ∀ (n : ℕ) [NeZero n], Endorelation.AntiSymmetric ((· ≠ ·) : ZMod n → ZMod n → Prop) :=
  fun h => Relations.Ne.not_anti_symmetric (S := ZMod 3) (h 3)

theorem anti_asymmetric :
    ∀ (n : ℕ) [NeZero n], Endorelation.AntiAsymmetric ((· ≠ ·) : ZMod n → ZMod n → Prop) :=
  fun n _ => Relations.Ne.anti_asymmetric

theorem transitive :
    ¬ ∀ (n : ℕ) [NeZero n], Endorelation.Transitive ((· ≠ ·) : ZMod n → ZMod n → Prop) :=
  fun h => Relations.Ne.not_transitive (S := ZMod 3) (h 3)

theorem anti_transitive :
    ¬ ∀ (n : ℕ) [NeZero n], Endorelation.AntiTransitive ((· ≠ ·) : ZMod n → ZMod n → Prop) :=
  fun h => Relations.Ne.not_anti_transitive (S := ZMod 3) (h 3)

theorem cotransitive :
    ∀ (n : ℕ) [NeZero n], Endorelation.Cotransitive ((· ≠ ·) : ZMod n → ZMod n → Prop) :=
  fun n _ => Relations.Ne.cotransitive

theorem quasi_transitive :
    ∀ (n : ℕ) [NeZero n], Endorelation.QuasiTransitive ((· ≠ ·) : ZMod n → ZMod n → Prop) :=
  fun n _ => Relations.Ne.quasi_transitive

theorem transitivity_of_incomparability :
    ∀ (n : ℕ) [NeZero n], Endorelation.TransitivityOfIncomparability ((· ≠ ·) : ZMod n → ZMod n → Prop) :=
  fun n _ => Relations.Ne.transitivity_of_incomparability

theorem well_founded :
    ¬ ∀ (n : ℕ) [NeZero n], Endorelation.WellFounded ((· ≠ ·) : ZMod n → ZMod n → Prop) :=
  fun h => Relations.Ne.not_well_founded (S := ZMod 3) (h 3)

theorem left_total :
    ¬ ∀ (n : ℕ) [NeZero n], Endorelation.LeftTotal ((· ≠ ·) : ZMod n → ZMod n → Prop) :=
  fun h => Relations.Ne.not_left_total_of_one (S := ZMod 1) (h 1)

theorem right_total :
    ¬ ∀ (n : ℕ) [NeZero n], Endorelation.RightTotal ((· ≠ ·) : ZMod n → ZMod n → Prop) :=
  fun h => Relations.Ne.not_right_total_of_one (S := ZMod 1) (h 1)

theorem left_unique :
    ¬ ∀ (n : ℕ) [NeZero n], Endorelation.LeftUnique ((· ≠ ·) : ZMod n → ZMod n → Prop) :=
  fun h => Relations.Ne.not_left_unique (S := ZMod 3) (h 3)

theorem right_unique :
    ¬ ∀ (n : ℕ) [NeZero n], Endorelation.RightUnique ((· ≠ ·) : ZMod n → ZMod n → Prop) :=
  fun h => Relations.Ne.not_right_unique (S := ZMod 3) (h 3)

theorem left_euclidean :
    ¬ ∀ (n : ℕ) [NeZero n], Endorelation.LeftEuclidean ((· ≠ ·) : ZMod n → ZMod n → Prop) :=
  fun h => Relations.Ne.not_left_euclidean (S := ZMod 3) (h 3)

theorem right_euclidean :
    ¬ ∀ (n : ℕ) [NeZero n], Endorelation.RightEuclidean ((· ≠ ·) : ZMod n → ZMod n → Prop) :=
  fun h => Relations.Ne.not_right_euclidean (S := ZMod 3) (h 3)

theorem downward_directed :
    ¬ ∀ (n : ℕ) [NeZero n], Endorelation.DownwardDirected ((· ≠ ·) : ZMod n → ZMod n → Prop) :=
  fun h => Relations.Ne.not_downward_directed_of_two pair two (h 2)

theorem upward_directed :
    ¬ ∀ (n : ℕ) [NeZero n], Endorelation.UpwardDirected ((· ≠ ·) : ZMod n → ZMod n → Prop) :=
  fun h => Relations.Ne.not_upward_directed_of_two pair two (h 2)

theorem difunctional :
    ¬ ∀ (n : ℕ) [NeZero n], Endorelation.Difunctional ((· ≠ ·) : ZMod n → ZMod n → Prop) :=
  fun h => Relations.Ne.not_difunctional (S := ZMod 3) (h 3)

theorem dense : ¬ ∀ (n : ℕ) [NeZero n], Endorelation.Dense ((· ≠ ·) : ZMod n → ZMod n → Prop) :=
  fun h => Relations.Ne.not_dense_of_two pair two (h 2)

theorem complete :
    ∀ (n : ℕ) [NeZero n], Endorelation.Complete ((· ≠ ·) : ZMod n → ZMod n → Prop) :=
  fun n _ => Relations.Ne.complete

theorem comparable :
    ∀ (n : ℕ) [NeZero n], ¬ Endorelation.Comparable ((· ≠ ·) : ZMod n → ZMod n → Prop) :=
  fun n _ => Relations.Ne.not_comparable

theorem incomparable :
    ¬ ∀ (n : ℕ) [NeZero n], Endorelation.Incomparable ((· ≠ ·) : ZMod n → ZMod n → Prop) :=
  fun h => Relations.Ne.not_incomparable (S := ZMod 3) (h 3)

theorem trichotomous :
    ¬ ∀ (n : ℕ) [NeZero n], Endorelation.Trichotomous ((· ≠ ·) : ZMod n → ZMod n → Prop) :=
  fun h => Relations.Ne.not_trichotomous (S := ZMod 3) (h 3)

theorem ferrers :
    ¬ ∀ (n : ℕ) [NeZero n], Endorelation.Ferrers ((· ≠ ·) : ZMod n → ZMod n → Prop) :=
  fun h => Relations.Ne.not_ferrers (S := ZMod 3) (h 3)

theorem semitransitive :
    ¬ ∀ (n : ℕ) [NeZero n], Endorelation.Semitransitive ((· ≠ ·) : ZMod n → ZMod n → Prop) :=
  fun h => Relations.Ne.not_semitransitive (S := ZMod 3) (h 3)

theorem has_increasing_pair :
    ∀ (n : ℕ) [NeZero n], ¬ Endorelation.HasIncreasingPair ((· ≠ ·) : ZMod n → ZMod n → Prop) :=
  fun n _ => Relations.Ne.not_has_increasing_pair

theorem has_least :
    ∀ (n : ℕ) [NeZero n], ¬ Endorelation.HasLeast ((· ≠ ·) : ZMod n → ZMod n → Prop) :=
  fun n _ => Relations.Ne.not_has_least

theorem has_greatest :
    ∀ (n : ℕ) [NeZero n], ¬ Endorelation.HasGreatest ((· ≠ ·) : ZMod n → ZMod n → Prop) :=
  fun n _ => Relations.Ne.not_has_greatest

theorem subsets_have_least :
    ∀ (n : ℕ) [NeZero n], ¬ Endorelation.SubsetsHaveLeast ((· ≠ ·) : ZMod n → ZMod n → Prop) :=
  fun n _ => Relations.Ne.not_subsets_have_least

theorem set_like : ∀ (n : ℕ) [NeZero n], Endorelation.SetLike ((· ≠ ·) : ZMod n → ZMod n → Prop) :=
  fun n _ => Endorelation.setLike _

theorem many_to_many :
    ¬ ∀ (n : ℕ) [NeZero n], Endorelation.ManyToMany ((· ≠ ·) : ZMod n → ZMod n → Prop) :=
  fun h => Relations.Ne.not_many_to_many_of_one (S := ZMod 1) (h 1)

theorem locally_finite :
    ∀ (n : ℕ) [NeZero n], Endorelation.LocallyFinite ((· ≠ ·) : ZMod n → ZMod n → Prop) :=
  fun n _ => Between.finite

end endorelation.cyclic.ne
