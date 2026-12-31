import Mathlib.Algebra.Group.End
import Mathlib.Data.Fintype.Perm
import Mathlib.Logic.Equiv.Fin.Rotate
import Odbas.Groups
import Odbas.Relations

/-! (Sₙ, =) -/

namespace endorelation.symmetric.eq
open Odbas

private instance : Relations.Three (Equiv.Perm (Fin 3)) := ⟨⟨1, Equiv.swap 0 1, Equiv.swap 1 2, by decide⟩⟩

theorem universal :
    ¬ ∀ (n : ℕ), Endorelation.Universal ((· = ·) : Equiv.Perm (Fin n) → Equiv.Perm (Fin n) → Prop) :=
  fun h => Relations.Eq.not_universal (S := Equiv.Perm (Fin 3)) (h 3)

theorem empty :
    ∀ (n : ℕ), ¬ Endorelation.Empty ((· = ·) : Equiv.Perm (Fin n) → Equiv.Perm (Fin n) → Prop) :=
  fun n => Relations.Eq.not_empty

theorem identity :
    ∀ (n : ℕ), Endorelation.Identity ((· = ·) : Equiv.Perm (Fin n) → Equiv.Perm (Fin n) → Prop) :=
  fun n => Relations.Eq.identity

theorem anti_identity :
    ∀ (n : ℕ), ¬ Endorelation.AntiIdentity ((· = ·) : Equiv.Perm (Fin n) → Equiv.Perm (Fin n) → Prop) :=
  fun n => Relations.Eq.not_anti_identity

theorem reflexive :
    ∀ (n : ℕ), Endorelation.Reflexive ((· = ·) : Equiv.Perm (Fin n) → Equiv.Perm (Fin n) → Prop) :=
  fun n => Relations.Eq.reflexive

theorem anti_reflexive :
    ∀ (n : ℕ), ¬ Endorelation.AntiReflexive ((· = ·) : Equiv.Perm (Fin n) → Equiv.Perm (Fin n) → Prop) :=
  fun n => Relations.Eq.not_anti_reflexive

theorem coreflexive :
    ∀ (n : ℕ), Endorelation.Coreflexive ((· = ·) : Equiv.Perm (Fin n) → Equiv.Perm (Fin n) → Prop) :=
  fun n => Relations.Eq.coreflexive

theorem anti_coreflexive :
    ∀ (n : ℕ), ¬ Endorelation.AntiCoreflexive ((· = ·) : Equiv.Perm (Fin n) → Equiv.Perm (Fin n) → Prop) :=
  fun n => Relations.Eq.not_anti_coreflexive

theorem left_quasi_reflexive :
    ∀ (n : ℕ), Endorelation.LeftQuasiReflexive ((· = ·) : Equiv.Perm (Fin n) → Equiv.Perm (Fin n) → Prop) :=
  fun n => Relations.Eq.left_quasi_reflexive

theorem right_quasi_reflexive :
    ∀ (n : ℕ), Endorelation.RightQuasiReflexive ((· = ·) : Equiv.Perm (Fin n) → Equiv.Perm (Fin n) → Prop) :=
  fun n => Relations.Eq.right_quasi_reflexive

theorem symmetric :
    ∀ (n : ℕ), Endorelation.Symmetric ((· = ·) : Equiv.Perm (Fin n) → Equiv.Perm (Fin n) → Prop) :=
  fun n => Relations.Eq.symmetric

theorem asymmetric :
    ∀ (n : ℕ), ¬ Endorelation.Asymmetric ((· = ·) : Equiv.Perm (Fin n) → Equiv.Perm (Fin n) → Prop) :=
  fun n => Relations.Eq.not_asymmetric

theorem anti_symmetric :
    ∀ (n : ℕ), Endorelation.AntiSymmetric ((· = ·) : Equiv.Perm (Fin n) → Equiv.Perm (Fin n) → Prop) :=
  fun n => Relations.Eq.anti_symmetric

theorem anti_asymmetric :
    ∀ (n : ℕ), ¬ Endorelation.AntiAsymmetric ((· = ·) : Equiv.Perm (Fin n) → Equiv.Perm (Fin n) → Prop) :=
  fun n => Relations.Eq.not_anti_asymmetric

theorem transitive :
    ∀ (n : ℕ), Endorelation.Transitive ((· = ·) : Equiv.Perm (Fin n) → Equiv.Perm (Fin n) → Prop) :=
  fun n => Relations.Eq.transitive

theorem anti_transitive :
    ∀ (n : ℕ), ¬ Endorelation.AntiTransitive ((· = ·) : Equiv.Perm (Fin n) → Equiv.Perm (Fin n) → Prop) :=
  fun n => Relations.Eq.not_anti_transitive

theorem cotransitive :
    ¬ ∀ (n : ℕ), Endorelation.Cotransitive ((· = ·) : Equiv.Perm (Fin n) → Equiv.Perm (Fin n) → Prop) :=
  fun h => Relations.Eq.not_cotransitive (S := Equiv.Perm (Fin 3)) (h 3)

theorem quasi_transitive :
    ∀ (n : ℕ), Endorelation.QuasiTransitive ((· = ·) : Equiv.Perm (Fin n) → Equiv.Perm (Fin n) → Prop) :=
  fun n => Relations.Eq.quasi_transitive

theorem transitivity_of_incomparability :
    ¬ ∀ (n : ℕ), Endorelation.TransitivityOfIncomparability ((· = ·) : Equiv.Perm (Fin n) → Equiv.Perm (Fin n) → Prop) :=
  fun h => Relations.Eq.not_transitivity_of_incomparability (S := Equiv.Perm (Fin 3)) (h 3)

theorem well_founded :
    ∀ (n : ℕ), ¬ Endorelation.WellFounded ((· = ·) : Equiv.Perm (Fin n) → Equiv.Perm (Fin n) → Prop) :=
  fun n => Relations.Eq.not_well_founded

theorem left_total :
    ∀ (n : ℕ), Endorelation.LeftTotal ((· = ·) : Equiv.Perm (Fin n) → Equiv.Perm (Fin n) → Prop) :=
  fun n => Relations.Eq.left_total

theorem right_total :
    ∀ (n : ℕ), Endorelation.RightTotal ((· = ·) : Equiv.Perm (Fin n) → Equiv.Perm (Fin n) → Prop) :=
  fun n => Relations.Eq.right_total

theorem left_unique :
    ∀ (n : ℕ), Endorelation.LeftUnique ((· = ·) : Equiv.Perm (Fin n) → Equiv.Perm (Fin n) → Prop) :=
  fun n => Relations.Eq.left_unique

theorem right_unique :
    ∀ (n : ℕ), Endorelation.RightUnique ((· = ·) : Equiv.Perm (Fin n) → Equiv.Perm (Fin n) → Prop) :=
  fun n => Relations.Eq.right_unique

theorem left_euclidean :
    ∀ (n : ℕ), Endorelation.LeftEuclidean ((· = ·) : Equiv.Perm (Fin n) → Equiv.Perm (Fin n) → Prop) :=
  fun n => Relations.Eq.left_euclidean

theorem right_euclidean :
    ∀ (n : ℕ), Endorelation.RightEuclidean ((· = ·) : Equiv.Perm (Fin n) → Equiv.Perm (Fin n) → Prop) :=
  fun n => Relations.Eq.right_euclidean

theorem downward_directed :
    ¬ ∀ (n : ℕ), Endorelation.DownwardDirected ((· = ·) : Equiv.Perm (Fin n) → Equiv.Perm (Fin n) → Prop) :=
  fun h => Relations.Eq.not_downward_directed (S := Equiv.Perm (Fin 3)) (h 3)

theorem upward_directed :
    ¬ ∀ (n : ℕ), Endorelation.UpwardDirected ((· = ·) : Equiv.Perm (Fin n) → Equiv.Perm (Fin n) → Prop) :=
  fun h => Relations.Eq.not_upward_directed (S := Equiv.Perm (Fin 3)) (h 3)

theorem difunctional :
    ∀ (n : ℕ), Endorelation.Difunctional ((· = ·) : Equiv.Perm (Fin n) → Equiv.Perm (Fin n) → Prop) :=
  fun n => Relations.Eq.difunctional

theorem dense :
    ∀ (n : ℕ), Endorelation.Dense ((· = ·) : Equiv.Perm (Fin n) → Equiv.Perm (Fin n) → Prop) :=
  fun n => Relations.Eq.dense

theorem complete :
    ¬ ∀ (n : ℕ), Endorelation.Complete ((· = ·) : Equiv.Perm (Fin n) → Equiv.Perm (Fin n) → Prop) :=
  fun h => Relations.Eq.not_complete (S := Equiv.Perm (Fin 3)) (h 3)

theorem comparable :
    ¬ ∀ (n : ℕ), Endorelation.Comparable ((· = ·) : Equiv.Perm (Fin n) → Equiv.Perm (Fin n) → Prop) :=
  fun h => Relations.Eq.not_comparable (S := Equiv.Perm (Fin 3)) (h 3)

theorem incomparable :
    ∀ (n : ℕ), ¬ Endorelation.Incomparable ((· = ·) : Equiv.Perm (Fin n) → Equiv.Perm (Fin n) → Prop) :=
  fun n => Relations.Eq.not_incomparable

theorem trichotomous :
    ∀ (n : ℕ), ¬ Endorelation.Trichotomous ((· = ·) : Equiv.Perm (Fin n) → Equiv.Perm (Fin n) → Prop) :=
  fun n => Relations.Eq.not_trichotomous

theorem ferrers :
    ¬ ∀ (n : ℕ), Endorelation.Ferrers ((· = ·) : Equiv.Perm (Fin n) → Equiv.Perm (Fin n) → Prop) :=
  fun h => Relations.Eq.not_ferrers (S := Equiv.Perm (Fin 3)) (h 3)

theorem semitransitive :
    ¬ ∀ (n : ℕ), Endorelation.Semitransitive ((· = ·) : Equiv.Perm (Fin n) → Equiv.Perm (Fin n) → Prop) :=
  fun h => Relations.Eq.not_semitransitive (S := Equiv.Perm (Fin 3)) (h 3)

theorem has_increasing_pair :
    ∀ (n : ℕ), Endorelation.HasIncreasingPair ((· = ·) : Equiv.Perm (Fin n) → Equiv.Perm (Fin n) → Prop) :=
  fun n => Relations.Eq.has_increasing_pair

theorem has_least :
    ¬ ∀ (n : ℕ), Endorelation.HasLeast ((· = ·) : Equiv.Perm (Fin n) → Equiv.Perm (Fin n) → Prop) :=
  fun h => Relations.Eq.not_has_least (S := Equiv.Perm (Fin 3)) (h 3)

theorem has_greatest :
    ¬ ∀ (n : ℕ), Endorelation.HasGreatest ((· = ·) : Equiv.Perm (Fin n) → Equiv.Perm (Fin n) → Prop) :=
  fun h => Relations.Eq.not_has_greatest (S := Equiv.Perm (Fin 3)) (h 3)

theorem subsets_have_least :
    ¬ ∀ (n : ℕ), Endorelation.SubsetsHaveLeast ((· = ·) : Equiv.Perm (Fin n) → Equiv.Perm (Fin n) → Prop) :=
  fun h => Relations.Eq.not_subsets_have_least (S := Equiv.Perm (Fin 3)) (h 3)

theorem set_like :
    ∀ (n : ℕ), Endorelation.SetLike ((· = ·) : Equiv.Perm (Fin n) → Equiv.Perm (Fin n) → Prop) :=
  fun n => Endorelation.setLike _

end endorelation.symmetric.eq
