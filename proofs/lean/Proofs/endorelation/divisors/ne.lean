import Mathlib.Tactic.IntervalCases
import Odbas.Between
import Odbas.Divisors
import Odbas.Relations
import Odbas.Sizes

/-! (Div(n), ≠) -/

namespace endorelation.divisors.ne
open Odbas

private theorem pair : (⟨1, by decide⟩ : Divisors 2) ≠ ⟨2, by decide⟩ := fun h => absurd (congrArg Subtype.val h) (by decide)
private theorem two : ∀ x : Divisors 2, x = (⟨1, by decide⟩ : Divisors 2) ∨ x = ⟨2, by decide⟩ := fun ⟨x, h⟩ => ((Nat.dvd_prime Nat.prime_two).mp h).imp Divisors.ext Divisors.ext
private instance : Relations.Three (Divisors 4) := ⟨⟨⟨1, by decide⟩, ⟨2, by decide⟩, ⟨4, by decide⟩, fun h => absurd (congrArg Subtype.val h) (by decide),
  fun h => absurd (congrArg Subtype.val h) (by decide), fun h => absurd (congrArg Subtype.val h) (by decide)⟩⟩
private instance : Subsingleton (Divisors 1) := ⟨fun a b => Divisors.ext ((Nat.dvd_one.mp a.2).trans (Nat.dvd_one.mp b.2).symm)⟩

theorem universal :
    ∀ (n : ℕ) [NeZero n], ¬ Endorelation.Universal ((· ≠ ·) : Odbas.Divisors n → Odbas.Divisors n → Prop) :=
  fun n _ => Relations.Ne.not_universal

theorem empty :
    ¬ ∀ (n : ℕ) [NeZero n], Endorelation.Empty ((· ≠ ·) : Odbas.Divisors n → Odbas.Divisors n → Prop) :=
  fun h => Relations.Ne.not_empty (S := Divisors 4) (h 4)

theorem identity :
    ∀ (n : ℕ) [NeZero n], ¬ Endorelation.Identity ((· ≠ ·) : Odbas.Divisors n → Odbas.Divisors n → Prop) :=
  fun n _ => Relations.Ne.not_identity

theorem anti_identity :
    ∀ (n : ℕ) [NeZero n], Endorelation.AntiIdentity ((· ≠ ·) : Odbas.Divisors n → Odbas.Divisors n → Prop) :=
  fun n _ => Relations.Ne.anti_identity

theorem reflexive :
    ∀ (n : ℕ) [NeZero n], ¬ Endorelation.Reflexive ((· ≠ ·) : Odbas.Divisors n → Odbas.Divisors n → Prop) :=
  fun n _ => Relations.Ne.not_reflexive

theorem anti_reflexive :
    ∀ (n : ℕ) [NeZero n], Endorelation.AntiReflexive ((· ≠ ·) : Odbas.Divisors n → Odbas.Divisors n → Prop) :=
  fun n _ => Relations.Ne.anti_reflexive

theorem coreflexive :
    ¬ ∀ (n : ℕ) [NeZero n], Endorelation.Coreflexive ((· ≠ ·) : Odbas.Divisors n → Odbas.Divisors n → Prop) :=
  fun h => Relations.Ne.not_coreflexive (S := Divisors 4) (h 4)

theorem anti_coreflexive :
    ∀ (n : ℕ) [NeZero n], Endorelation.AntiCoreflexive ((· ≠ ·) : Odbas.Divisors n → Odbas.Divisors n → Prop) :=
  fun n _ => Relations.Ne.anti_coreflexive

theorem left_quasi_reflexive :
    ¬ ∀ (n : ℕ) [NeZero n], Endorelation.LeftQuasiReflexive ((· ≠ ·) : Odbas.Divisors n → Odbas.Divisors n → Prop) :=
  fun h => Relations.Ne.not_left_quasi_reflexive (S := Divisors 4) (h 4)

theorem right_quasi_reflexive :
    ¬ ∀ (n : ℕ) [NeZero n], Endorelation.RightQuasiReflexive ((· ≠ ·) : Odbas.Divisors n → Odbas.Divisors n → Prop) :=
  fun h => Relations.Ne.not_right_quasi_reflexive (S := Divisors 4) (h 4)

theorem symmetric :
    ∀ (n : ℕ) [NeZero n], Endorelation.Symmetric ((· ≠ ·) : Odbas.Divisors n → Odbas.Divisors n → Prop) :=
  fun n _ => Relations.Ne.symmetric

theorem asymmetric :
    ¬ ∀ (n : ℕ) [NeZero n], Endorelation.Asymmetric ((· ≠ ·) : Odbas.Divisors n → Odbas.Divisors n → Prop) :=
  fun h => Relations.Ne.not_asymmetric (S := Divisors 4) (h 4)

theorem anti_symmetric :
    ¬ ∀ (n : ℕ) [NeZero n], Endorelation.AntiSymmetric ((· ≠ ·) : Odbas.Divisors n → Odbas.Divisors n → Prop) :=
  fun h => Relations.Ne.not_anti_symmetric (S := Divisors 4) (h 4)

theorem anti_asymmetric :
    ∀ (n : ℕ) [NeZero n], Endorelation.AntiAsymmetric ((· ≠ ·) : Odbas.Divisors n → Odbas.Divisors n → Prop) :=
  fun n _ => Relations.Ne.anti_asymmetric

theorem transitive :
    ¬ ∀ (n : ℕ) [NeZero n], Endorelation.Transitive ((· ≠ ·) : Odbas.Divisors n → Odbas.Divisors n → Prop) :=
  fun h => Relations.Ne.not_transitive (S := Divisors 4) (h 4)

theorem anti_transitive :
    ¬ ∀ (n : ℕ) [NeZero n], Endorelation.AntiTransitive ((· ≠ ·) : Odbas.Divisors n → Odbas.Divisors n → Prop) :=
  fun h => Relations.Ne.not_anti_transitive (S := Divisors 4) (h 4)

theorem cotransitive :
    ∀ (n : ℕ) [NeZero n], Endorelation.Cotransitive ((· ≠ ·) : Odbas.Divisors n → Odbas.Divisors n → Prop) :=
  fun n _ => Relations.Ne.cotransitive

theorem quasi_transitive :
    ∀ (n : ℕ) [NeZero n], Endorelation.QuasiTransitive ((· ≠ ·) : Odbas.Divisors n → Odbas.Divisors n → Prop) :=
  fun n _ => Relations.Ne.quasi_transitive

theorem transitivity_of_incomparability :
    ∀ (n : ℕ) [NeZero n], Endorelation.TransitivityOfIncomparability ((· ≠ ·) : Odbas.Divisors n → Odbas.Divisors n → Prop) :=
  fun n _ => Relations.Ne.transitivity_of_incomparability

theorem well_founded :
    ¬ ∀ (n : ℕ) [NeZero n], Endorelation.WellFounded ((· ≠ ·) : Odbas.Divisors n → Odbas.Divisors n → Prop) :=
  fun h => Relations.Ne.not_well_founded (S := Divisors 4) (h 4)

theorem left_total :
    ¬ ∀ (n : ℕ) [NeZero n], Endorelation.LeftTotal ((· ≠ ·) : Odbas.Divisors n → Odbas.Divisors n → Prop) :=
  fun h => Relations.Ne.not_left_total_of_one (S := Divisors 1) (h 1)

theorem right_total :
    ¬ ∀ (n : ℕ) [NeZero n], Endorelation.RightTotal ((· ≠ ·) : Odbas.Divisors n → Odbas.Divisors n → Prop) :=
  fun h => Relations.Ne.not_right_total_of_one (S := Divisors 1) (h 1)

theorem left_unique :
    ¬ ∀ (n : ℕ) [NeZero n], Endorelation.LeftUnique ((· ≠ ·) : Odbas.Divisors n → Odbas.Divisors n → Prop) :=
  fun h => Relations.Ne.not_left_unique (S := Divisors 4) (h 4)

theorem right_unique :
    ¬ ∀ (n : ℕ) [NeZero n], Endorelation.RightUnique ((· ≠ ·) : Odbas.Divisors n → Odbas.Divisors n → Prop) :=
  fun h => Relations.Ne.not_right_unique (S := Divisors 4) (h 4)

theorem left_euclidean :
    ¬ ∀ (n : ℕ) [NeZero n], Endorelation.LeftEuclidean ((· ≠ ·) : Odbas.Divisors n → Odbas.Divisors n → Prop) :=
  fun h => Relations.Ne.not_left_euclidean (S := Divisors 4) (h 4)

theorem right_euclidean :
    ¬ ∀ (n : ℕ) [NeZero n], Endorelation.RightEuclidean ((· ≠ ·) : Odbas.Divisors n → Odbas.Divisors n → Prop) :=
  fun h => Relations.Ne.not_right_euclidean (S := Divisors 4) (h 4)

theorem downward_directed :
    ¬ ∀ (n : ℕ) [NeZero n], Endorelation.DownwardDirected ((· ≠ ·) : Odbas.Divisors n → Odbas.Divisors n → Prop) :=
  fun h => Relations.Ne.not_downward_directed_of_two pair two (h 2)

theorem upward_directed :
    ¬ ∀ (n : ℕ) [NeZero n], Endorelation.UpwardDirected ((· ≠ ·) : Odbas.Divisors n → Odbas.Divisors n → Prop) :=
  fun h => Relations.Ne.not_upward_directed_of_two pair two (h 2)

theorem difunctional :
    ¬ ∀ (n : ℕ) [NeZero n], Endorelation.Difunctional ((· ≠ ·) : Odbas.Divisors n → Odbas.Divisors n → Prop) :=
  fun h => Relations.Ne.not_difunctional (S := Divisors 4) (h 4)

theorem dense :
    ¬ ∀ (n : ℕ) [NeZero n], Endorelation.Dense ((· ≠ ·) : Odbas.Divisors n → Odbas.Divisors n → Prop) :=
  fun h => Relations.Ne.not_dense_of_two pair two (h 2)

theorem complete :
    ∀ (n : ℕ) [NeZero n], Endorelation.Complete ((· ≠ ·) : Odbas.Divisors n → Odbas.Divisors n → Prop) :=
  fun n _ => Relations.Ne.complete

theorem comparable :
    ∀ (n : ℕ) [NeZero n], ¬ Endorelation.Comparable ((· ≠ ·) : Odbas.Divisors n → Odbas.Divisors n → Prop) :=
  fun n _ => Relations.Ne.not_comparable

theorem incomparable :
    ¬ ∀ (n : ℕ) [NeZero n], Endorelation.Incomparable ((· ≠ ·) : Odbas.Divisors n → Odbas.Divisors n → Prop) :=
  fun h => Relations.Ne.not_incomparable (S := Divisors 4) (h 4)

theorem trichotomous :
    ¬ ∀ (n : ℕ) [NeZero n], Endorelation.Trichotomous ((· ≠ ·) : Odbas.Divisors n → Odbas.Divisors n → Prop) :=
  fun h => Relations.Ne.not_trichotomous (S := Divisors 4) (h 4)

theorem ferrers :
    ¬ ∀ (n : ℕ) [NeZero n], Endorelation.Ferrers ((· ≠ ·) : Odbas.Divisors n → Odbas.Divisors n → Prop) :=
  fun h => Relations.Ne.not_ferrers (S := Divisors 4) (h 4)

theorem semitransitive :
    ¬ ∀ (n : ℕ) [NeZero n], Endorelation.Semitransitive ((· ≠ ·) : Odbas.Divisors n → Odbas.Divisors n → Prop) :=
  fun h => Relations.Ne.not_semitransitive (S := Divisors 4) (h 4)

theorem has_increasing_pair :
    ∀ (n : ℕ) [NeZero n], ¬ Endorelation.HasIncreasingPair ((· ≠ ·) : Odbas.Divisors n → Odbas.Divisors n → Prop) :=
  fun n _ => Relations.Ne.not_has_increasing_pair

theorem has_least :
    ∀ (n : ℕ) [NeZero n], ¬ Endorelation.HasLeast ((· ≠ ·) : Odbas.Divisors n → Odbas.Divisors n → Prop) :=
  fun n _ => Relations.Ne.not_has_least

theorem has_greatest :
    ∀ (n : ℕ) [NeZero n], ¬ Endorelation.HasGreatest ((· ≠ ·) : Odbas.Divisors n → Odbas.Divisors n → Prop) :=
  fun n _ => Relations.Ne.not_has_greatest

theorem subsets_have_least :
    ∀ (n : ℕ) [NeZero n], ¬ Endorelation.SubsetsHaveLeast ((· ≠ ·) : Odbas.Divisors n → Odbas.Divisors n → Prop) :=
  fun n _ => Relations.Ne.not_subsets_have_least

theorem set_like :
    ∀ (n : ℕ) [NeZero n], Endorelation.SetLike ((· ≠ ·) : Odbas.Divisors n → Odbas.Divisors n → Prop) :=
  fun n _ => Endorelation.setLike _

theorem many_to_many :
    ¬ ∀ (n : ℕ) [NeZero n], Endorelation.ManyToMany ((· ≠ ·) : Odbas.Divisors n → Odbas.Divisors n → Prop) :=
  fun h => Relations.Ne.not_many_to_many_of_one (S := Divisors 1) (h 1)

theorem locally_finite :
    ∀ (n : ℕ) [NeZero n], Endorelation.LocallyFinite ((· ≠ ·) : Odbas.Divisors n → Odbas.Divisors n → Prop) :=
  fun n _ => Between.finite

end endorelation.divisors.ne
