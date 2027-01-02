import Mathlib.Algebra.Group.End
import Mathlib.Data.Fintype.Perm
import Mathlib.Logic.Equiv.Fin.Rotate
import Odbas.Between
import Odbas.Groups
import Odbas.Relations
import Odbas.Sizes

/-! (Sₙ, ≠) -/

namespace endorelation.symmetric.ne
open Odbas

private theorem pair : (1 : Equiv.Perm (Fin 2)) ≠ Equiv.swap 0 1 := by decide
private theorem two : ∀ x : Equiv.Perm (Fin 2), x = (1 : Equiv.Perm (Fin 2)) ∨ x = Equiv.swap 0 1 := by decide
private instance : Relations.Three (Equiv.Perm (Fin 3)) := ⟨⟨1, Equiv.swap 0 1, Equiv.swap 1 2, by decide⟩⟩

theorem universal :
    ∀ (n : ℕ), ¬ Endorelation.Universal ((· ≠ ·) : Equiv.Perm (Fin n) → Equiv.Perm (Fin n) → Prop) :=
  fun n => Relations.Ne.not_universal

theorem empty :
    ¬ ∀ (n : ℕ), Endorelation.Empty ((· ≠ ·) : Equiv.Perm (Fin n) → Equiv.Perm (Fin n) → Prop) :=
  fun h => Relations.Ne.not_empty (S := Equiv.Perm (Fin 3)) (h 3)

theorem identity :
    ∀ (n : ℕ), ¬ Endorelation.Identity ((· ≠ ·) : Equiv.Perm (Fin n) → Equiv.Perm (Fin n) → Prop) :=
  fun n => Relations.Ne.not_identity

theorem anti_identity :
    ∀ (n : ℕ), Endorelation.AntiIdentity ((· ≠ ·) : Equiv.Perm (Fin n) → Equiv.Perm (Fin n) → Prop) :=
  fun n => Relations.Ne.anti_identity

theorem reflexive :
    ∀ (n : ℕ), ¬ Endorelation.Reflexive ((· ≠ ·) : Equiv.Perm (Fin n) → Equiv.Perm (Fin n) → Prop) :=
  fun n => Relations.Ne.not_reflexive

theorem anti_reflexive :
    ∀ (n : ℕ), Endorelation.AntiReflexive ((· ≠ ·) : Equiv.Perm (Fin n) → Equiv.Perm (Fin n) → Prop) :=
  fun n => Relations.Ne.anti_reflexive

theorem coreflexive :
    ¬ ∀ (n : ℕ), Endorelation.Coreflexive ((· ≠ ·) : Equiv.Perm (Fin n) → Equiv.Perm (Fin n) → Prop) :=
  fun h => Relations.Ne.not_coreflexive (S := Equiv.Perm (Fin 3)) (h 3)

theorem anti_coreflexive :
    ∀ (n : ℕ), Endorelation.AntiCoreflexive ((· ≠ ·) : Equiv.Perm (Fin n) → Equiv.Perm (Fin n) → Prop) :=
  fun n => Relations.Ne.anti_coreflexive

theorem left_quasi_reflexive :
    ¬ ∀ (n : ℕ), Endorelation.LeftQuasiReflexive ((· ≠ ·) : Equiv.Perm (Fin n) → Equiv.Perm (Fin n) → Prop) :=
  fun h => Relations.Ne.not_left_quasi_reflexive (S := Equiv.Perm (Fin 3)) (h 3)

theorem right_quasi_reflexive :
    ¬ ∀ (n : ℕ), Endorelation.RightQuasiReflexive ((· ≠ ·) : Equiv.Perm (Fin n) → Equiv.Perm (Fin n) → Prop) :=
  fun h => Relations.Ne.not_right_quasi_reflexive (S := Equiv.Perm (Fin 3)) (h 3)

theorem symmetric :
    ∀ (n : ℕ), Endorelation.Symmetric ((· ≠ ·) : Equiv.Perm (Fin n) → Equiv.Perm (Fin n) → Prop) :=
  fun n => Relations.Ne.symmetric

theorem asymmetric :
    ¬ ∀ (n : ℕ), Endorelation.Asymmetric ((· ≠ ·) : Equiv.Perm (Fin n) → Equiv.Perm (Fin n) → Prop) :=
  fun h => Relations.Ne.not_asymmetric (S := Equiv.Perm (Fin 3)) (h 3)

theorem anti_symmetric :
    ¬ ∀ (n : ℕ), Endorelation.AntiSymmetric ((· ≠ ·) : Equiv.Perm (Fin n) → Equiv.Perm (Fin n) → Prop) :=
  fun h => Relations.Ne.not_anti_symmetric (S := Equiv.Perm (Fin 3)) (h 3)

theorem anti_asymmetric :
    ∀ (n : ℕ), Endorelation.AntiAsymmetric ((· ≠ ·) : Equiv.Perm (Fin n) → Equiv.Perm (Fin n) → Prop) :=
  fun n => Relations.Ne.anti_asymmetric

theorem transitive :
    ¬ ∀ (n : ℕ), Endorelation.Transitive ((· ≠ ·) : Equiv.Perm (Fin n) → Equiv.Perm (Fin n) → Prop) :=
  fun h => Relations.Ne.not_transitive (S := Equiv.Perm (Fin 3)) (h 3)

theorem anti_transitive :
    ¬ ∀ (n : ℕ), Endorelation.AntiTransitive ((· ≠ ·) : Equiv.Perm (Fin n) → Equiv.Perm (Fin n) → Prop) :=
  fun h => Relations.Ne.not_anti_transitive (S := Equiv.Perm (Fin 3)) (h 3)

theorem cotransitive :
    ∀ (n : ℕ), Endorelation.Cotransitive ((· ≠ ·) : Equiv.Perm (Fin n) → Equiv.Perm (Fin n) → Prop) :=
  fun n => Relations.Ne.cotransitive

theorem quasi_transitive :
    ∀ (n : ℕ), Endorelation.QuasiTransitive ((· ≠ ·) : Equiv.Perm (Fin n) → Equiv.Perm (Fin n) → Prop) :=
  fun n => Relations.Ne.quasi_transitive

theorem transitivity_of_incomparability :
    ∀ (n : ℕ), Endorelation.TransitivityOfIncomparability ((· ≠ ·) : Equiv.Perm (Fin n) → Equiv.Perm (Fin n) → Prop) :=
  fun n => Relations.Ne.transitivity_of_incomparability

theorem well_founded :
    ¬ ∀ (n : ℕ), Endorelation.WellFounded ((· ≠ ·) : Equiv.Perm (Fin n) → Equiv.Perm (Fin n) → Prop) :=
  fun h => Relations.Ne.not_well_founded (S := Equiv.Perm (Fin 3)) (h 3)

theorem left_total :
    ¬ ∀ (n : ℕ), Endorelation.LeftTotal ((· ≠ ·) : Equiv.Perm (Fin n) → Equiv.Perm (Fin n) → Prop) :=
  fun h => Relations.Ne.not_left_total_of_one (S := Equiv.Perm (Fin 0)) (h 0)

theorem right_total :
    ¬ ∀ (n : ℕ), Endorelation.RightTotal ((· ≠ ·) : Equiv.Perm (Fin n) → Equiv.Perm (Fin n) → Prop) :=
  fun h => Relations.Ne.not_right_total_of_one (S := Equiv.Perm (Fin 0)) (h 0)

theorem left_unique :
    ¬ ∀ (n : ℕ), Endorelation.LeftUnique ((· ≠ ·) : Equiv.Perm (Fin n) → Equiv.Perm (Fin n) → Prop) :=
  fun h => Relations.Ne.not_left_unique (S := Equiv.Perm (Fin 3)) (h 3)

theorem right_unique :
    ¬ ∀ (n : ℕ), Endorelation.RightUnique ((· ≠ ·) : Equiv.Perm (Fin n) → Equiv.Perm (Fin n) → Prop) :=
  fun h => Relations.Ne.not_right_unique (S := Equiv.Perm (Fin 3)) (h 3)

theorem left_euclidean :
    ¬ ∀ (n : ℕ), Endorelation.LeftEuclidean ((· ≠ ·) : Equiv.Perm (Fin n) → Equiv.Perm (Fin n) → Prop) :=
  fun h => Relations.Ne.not_left_euclidean (S := Equiv.Perm (Fin 3)) (h 3)

theorem right_euclidean :
    ¬ ∀ (n : ℕ), Endorelation.RightEuclidean ((· ≠ ·) : Equiv.Perm (Fin n) → Equiv.Perm (Fin n) → Prop) :=
  fun h => Relations.Ne.not_right_euclidean (S := Equiv.Perm (Fin 3)) (h 3)

theorem downward_directed :
    ¬ ∀ (n : ℕ), Endorelation.DownwardDirected ((· ≠ ·) : Equiv.Perm (Fin n) → Equiv.Perm (Fin n) → Prop) :=
  fun h => Relations.Ne.not_downward_directed_of_two pair two (h 2)

theorem upward_directed :
    ¬ ∀ (n : ℕ), Endorelation.UpwardDirected ((· ≠ ·) : Equiv.Perm (Fin n) → Equiv.Perm (Fin n) → Prop) :=
  fun h => Relations.Ne.not_upward_directed_of_two pair two (h 2)

theorem difunctional :
    ¬ ∀ (n : ℕ), Endorelation.Difunctional ((· ≠ ·) : Equiv.Perm (Fin n) → Equiv.Perm (Fin n) → Prop) :=
  fun h => Relations.Ne.not_difunctional (S := Equiv.Perm (Fin 3)) (h 3)

theorem dense :
    ¬ ∀ (n : ℕ), Endorelation.Dense ((· ≠ ·) : Equiv.Perm (Fin n) → Equiv.Perm (Fin n) → Prop) :=
  fun h => Relations.Ne.not_dense_of_two pair two (h 2)

theorem complete :
    ∀ (n : ℕ), Endorelation.Complete ((· ≠ ·) : Equiv.Perm (Fin n) → Equiv.Perm (Fin n) → Prop) :=
  fun n => Relations.Ne.complete

theorem comparable :
    ∀ (n : ℕ), ¬ Endorelation.Comparable ((· ≠ ·) : Equiv.Perm (Fin n) → Equiv.Perm (Fin n) → Prop) :=
  fun n => Relations.Ne.not_comparable

theorem incomparable :
    ¬ ∀ (n : ℕ), Endorelation.Incomparable ((· ≠ ·) : Equiv.Perm (Fin n) → Equiv.Perm (Fin n) → Prop) :=
  fun h => Relations.Ne.not_incomparable (S := Equiv.Perm (Fin 3)) (h 3)

theorem trichotomous :
    ¬ ∀ (n : ℕ), Endorelation.Trichotomous ((· ≠ ·) : Equiv.Perm (Fin n) → Equiv.Perm (Fin n) → Prop) :=
  fun h => Relations.Ne.not_trichotomous (S := Equiv.Perm (Fin 3)) (h 3)

theorem ferrers :
    ¬ ∀ (n : ℕ), Endorelation.Ferrers ((· ≠ ·) : Equiv.Perm (Fin n) → Equiv.Perm (Fin n) → Prop) :=
  fun h => Relations.Ne.not_ferrers (S := Equiv.Perm (Fin 3)) (h 3)

theorem semitransitive :
    ¬ ∀ (n : ℕ), Endorelation.Semitransitive ((· ≠ ·) : Equiv.Perm (Fin n) → Equiv.Perm (Fin n) → Prop) :=
  fun h => Relations.Ne.not_semitransitive (S := Equiv.Perm (Fin 3)) (h 3)

theorem has_increasing_pair :
    ∀ (n : ℕ), ¬ Endorelation.HasIncreasingPair ((· ≠ ·) : Equiv.Perm (Fin n) → Equiv.Perm (Fin n) → Prop) :=
  fun n => Relations.Ne.not_has_increasing_pair

theorem has_least :
    ∀ (n : ℕ), ¬ Endorelation.HasLeast ((· ≠ ·) : Equiv.Perm (Fin n) → Equiv.Perm (Fin n) → Prop) :=
  fun n => Relations.Ne.not_has_least

theorem has_greatest :
    ∀ (n : ℕ), ¬ Endorelation.HasGreatest ((· ≠ ·) : Equiv.Perm (Fin n) → Equiv.Perm (Fin n) → Prop) :=
  fun n => Relations.Ne.not_has_greatest

theorem subsets_have_least :
    ∀ (n : ℕ), ¬ Endorelation.SubsetsHaveLeast ((· ≠ ·) : Equiv.Perm (Fin n) → Equiv.Perm (Fin n) → Prop) :=
  fun n => Relations.Ne.not_subsets_have_least

theorem set_like :
    ∀ (n : ℕ), Endorelation.SetLike ((· ≠ ·) : Equiv.Perm (Fin n) → Equiv.Perm (Fin n) → Prop) :=
  fun n => Endorelation.setLike _

theorem many_to_many :
    ¬ ∀ (n : ℕ), Endorelation.ManyToMany ((· ≠ ·) : Equiv.Perm (Fin n) → Equiv.Perm (Fin n) → Prop) :=
  fun h => Relations.Ne.not_many_to_many_of_one (S := Equiv.Perm (Fin 0)) (h 0)

theorem locally_finite :
    ∀ (n : ℕ), Endorelation.LocallyFinite ((· ≠ ·) : Equiv.Perm (Fin n) → Equiv.Perm (Fin n) → Prop) :=
  fun n => Between.finite

end endorelation.symmetric.ne
