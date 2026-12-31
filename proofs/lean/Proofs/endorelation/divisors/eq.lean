import Mathlib.Tactic.IntervalCases
import Odbas.Divisors
import Odbas.Relations
import Odbas.Sizes

/-! (Div(n), =) -/

namespace endorelation.divisors.eq
open Odbas

private instance : Relations.Three (Divisors 4) := ⟨⟨⟨1, by decide⟩, ⟨2, by decide⟩, ⟨4, by decide⟩, fun h => absurd (congrArg Subtype.val h) (by decide),
  fun h => absurd (congrArg Subtype.val h) (by decide), fun h => absurd (congrArg Subtype.val h) (by decide)⟩⟩

theorem universal :
    ¬ ∀ (n : ℕ) [NeZero n], Endorelation.Universal ((· = ·) : Odbas.Divisors n → Odbas.Divisors n → Prop) :=
  fun h => Relations.Eq.not_universal (S := Divisors 4) (h 4)

theorem empty :
    ∀ (n : ℕ) [NeZero n], ¬ Endorelation.Empty ((· = ·) : Odbas.Divisors n → Odbas.Divisors n → Prop) :=
  fun n _ => Relations.Eq.not_empty

theorem identity :
    ∀ (n : ℕ) [NeZero n], Endorelation.Identity ((· = ·) : Odbas.Divisors n → Odbas.Divisors n → Prop) :=
  fun n _ => Relations.Eq.identity

theorem anti_identity :
    ∀ (n : ℕ) [NeZero n], ¬ Endorelation.AntiIdentity ((· = ·) : Odbas.Divisors n → Odbas.Divisors n → Prop) :=
  fun n _ => Relations.Eq.not_anti_identity

theorem reflexive :
    ∀ (n : ℕ) [NeZero n], Endorelation.Reflexive ((· = ·) : Odbas.Divisors n → Odbas.Divisors n → Prop) :=
  fun n _ => Relations.Eq.reflexive

theorem anti_reflexive :
    ∀ (n : ℕ) [NeZero n], ¬ Endorelation.AntiReflexive ((· = ·) : Odbas.Divisors n → Odbas.Divisors n → Prop) :=
  fun n _ => Relations.Eq.not_anti_reflexive

theorem coreflexive :
    ∀ (n : ℕ) [NeZero n], Endorelation.Coreflexive ((· = ·) : Odbas.Divisors n → Odbas.Divisors n → Prop) :=
  fun n _ => Relations.Eq.coreflexive

theorem anti_coreflexive :
    ∀ (n : ℕ) [NeZero n], ¬ Endorelation.AntiCoreflexive ((· = ·) : Odbas.Divisors n → Odbas.Divisors n → Prop) :=
  fun n _ => Relations.Eq.not_anti_coreflexive

theorem left_quasi_reflexive :
    ∀ (n : ℕ) [NeZero n], Endorelation.LeftQuasiReflexive ((· = ·) : Odbas.Divisors n → Odbas.Divisors n → Prop) :=
  fun n _ => Relations.Eq.left_quasi_reflexive

theorem right_quasi_reflexive :
    ∀ (n : ℕ) [NeZero n], Endorelation.RightQuasiReflexive ((· = ·) : Odbas.Divisors n → Odbas.Divisors n → Prop) :=
  fun n _ => Relations.Eq.right_quasi_reflexive

theorem symmetric :
    ∀ (n : ℕ) [NeZero n], Endorelation.Symmetric ((· = ·) : Odbas.Divisors n → Odbas.Divisors n → Prop) :=
  fun n _ => Relations.Eq.symmetric

theorem asymmetric :
    ∀ (n : ℕ) [NeZero n], ¬ Endorelation.Asymmetric ((· = ·) : Odbas.Divisors n → Odbas.Divisors n → Prop) :=
  fun n _ => Relations.Eq.not_asymmetric

theorem anti_symmetric :
    ∀ (n : ℕ) [NeZero n], Endorelation.AntiSymmetric ((· = ·) : Odbas.Divisors n → Odbas.Divisors n → Prop) :=
  fun n _ => Relations.Eq.anti_symmetric

theorem anti_asymmetric :
    ∀ (n : ℕ) [NeZero n], ¬ Endorelation.AntiAsymmetric ((· = ·) : Odbas.Divisors n → Odbas.Divisors n → Prop) :=
  fun n _ => Relations.Eq.not_anti_asymmetric

theorem transitive :
    ∀ (n : ℕ) [NeZero n], Endorelation.Transitive ((· = ·) : Odbas.Divisors n → Odbas.Divisors n → Prop) :=
  fun n _ => Relations.Eq.transitive

theorem anti_transitive :
    ∀ (n : ℕ) [NeZero n], ¬ Endorelation.AntiTransitive ((· = ·) : Odbas.Divisors n → Odbas.Divisors n → Prop) :=
  fun n _ => Relations.Eq.not_anti_transitive

theorem cotransitive :
    ¬ ∀ (n : ℕ) [NeZero n], Endorelation.Cotransitive ((· = ·) : Odbas.Divisors n → Odbas.Divisors n → Prop) :=
  fun h => Relations.Eq.not_cotransitive (S := Divisors 4) (h 4)

theorem quasi_transitive :
    ∀ (n : ℕ) [NeZero n], Endorelation.QuasiTransitive ((· = ·) : Odbas.Divisors n → Odbas.Divisors n → Prop) :=
  fun n _ => Relations.Eq.quasi_transitive

theorem transitivity_of_incomparability :
    ¬ ∀ (n : ℕ) [NeZero n], Endorelation.TransitivityOfIncomparability ((· = ·) : Odbas.Divisors n → Odbas.Divisors n → Prop) :=
  fun h => Relations.Eq.not_transitivity_of_incomparability (S := Divisors 4) (h 4)

theorem well_founded :
    ∀ (n : ℕ) [NeZero n], ¬ Endorelation.WellFounded ((· = ·) : Odbas.Divisors n → Odbas.Divisors n → Prop) :=
  fun n _ => Relations.Eq.not_well_founded

theorem left_total :
    ∀ (n : ℕ) [NeZero n], Endorelation.LeftTotal ((· = ·) : Odbas.Divisors n → Odbas.Divisors n → Prop) :=
  fun n _ => Relations.Eq.left_total

theorem right_total :
    ∀ (n : ℕ) [NeZero n], Endorelation.RightTotal ((· = ·) : Odbas.Divisors n → Odbas.Divisors n → Prop) :=
  fun n _ => Relations.Eq.right_total

theorem left_unique :
    ∀ (n : ℕ) [NeZero n], Endorelation.LeftUnique ((· = ·) : Odbas.Divisors n → Odbas.Divisors n → Prop) :=
  fun n _ => Relations.Eq.left_unique

theorem right_unique :
    ∀ (n : ℕ) [NeZero n], Endorelation.RightUnique ((· = ·) : Odbas.Divisors n → Odbas.Divisors n → Prop) :=
  fun n _ => Relations.Eq.right_unique

theorem left_euclidean :
    ∀ (n : ℕ) [NeZero n], Endorelation.LeftEuclidean ((· = ·) : Odbas.Divisors n → Odbas.Divisors n → Prop) :=
  fun n _ => Relations.Eq.left_euclidean

theorem right_euclidean :
    ∀ (n : ℕ) [NeZero n], Endorelation.RightEuclidean ((· = ·) : Odbas.Divisors n → Odbas.Divisors n → Prop) :=
  fun n _ => Relations.Eq.right_euclidean

theorem downward_directed :
    ¬ ∀ (n : ℕ) [NeZero n], Endorelation.DownwardDirected ((· = ·) : Odbas.Divisors n → Odbas.Divisors n → Prop) :=
  fun h => Relations.Eq.not_downward_directed (S := Divisors 4) (h 4)

theorem upward_directed :
    ¬ ∀ (n : ℕ) [NeZero n], Endorelation.UpwardDirected ((· = ·) : Odbas.Divisors n → Odbas.Divisors n → Prop) :=
  fun h => Relations.Eq.not_upward_directed (S := Divisors 4) (h 4)

theorem difunctional :
    ∀ (n : ℕ) [NeZero n], Endorelation.Difunctional ((· = ·) : Odbas.Divisors n → Odbas.Divisors n → Prop) :=
  fun n _ => Relations.Eq.difunctional

theorem dense :
    ∀ (n : ℕ) [NeZero n], Endorelation.Dense ((· = ·) : Odbas.Divisors n → Odbas.Divisors n → Prop) :=
  fun n _ => Relations.Eq.dense

theorem complete :
    ¬ ∀ (n : ℕ) [NeZero n], Endorelation.Complete ((· = ·) : Odbas.Divisors n → Odbas.Divisors n → Prop) :=
  fun h => Relations.Eq.not_complete (S := Divisors 4) (h 4)

theorem comparable :
    ¬ ∀ (n : ℕ) [NeZero n], Endorelation.Comparable ((· = ·) : Odbas.Divisors n → Odbas.Divisors n → Prop) :=
  fun h => Relations.Eq.not_comparable (S := Divisors 4) (h 4)

theorem incomparable :
    ∀ (n : ℕ) [NeZero n], ¬ Endorelation.Incomparable ((· = ·) : Odbas.Divisors n → Odbas.Divisors n → Prop) :=
  fun n _ => Relations.Eq.not_incomparable

theorem trichotomous :
    ∀ (n : ℕ) [NeZero n], ¬ Endorelation.Trichotomous ((· = ·) : Odbas.Divisors n → Odbas.Divisors n → Prop) :=
  fun n _ => Relations.Eq.not_trichotomous

theorem ferrers :
    ¬ ∀ (n : ℕ) [NeZero n], Endorelation.Ferrers ((· = ·) : Odbas.Divisors n → Odbas.Divisors n → Prop) :=
  fun h => Relations.Eq.not_ferrers (S := Divisors 4) (h 4)

theorem semitransitive :
    ¬ ∀ (n : ℕ) [NeZero n], Endorelation.Semitransitive ((· = ·) : Odbas.Divisors n → Odbas.Divisors n → Prop) :=
  fun h => Relations.Eq.not_semitransitive (S := Divisors 4) (h 4)

theorem has_increasing_pair :
    ∀ (n : ℕ) [NeZero n], Endorelation.HasIncreasingPair ((· = ·) : Odbas.Divisors n → Odbas.Divisors n → Prop) :=
  fun n _ => Relations.Eq.has_increasing_pair

theorem has_least :
    ¬ ∀ (n : ℕ) [NeZero n], Endorelation.HasLeast ((· = ·) : Odbas.Divisors n → Odbas.Divisors n → Prop) :=
  fun h => Relations.Eq.not_has_least (S := Divisors 4) (h 4)

theorem has_greatest :
    ¬ ∀ (n : ℕ) [NeZero n], Endorelation.HasGreatest ((· = ·) : Odbas.Divisors n → Odbas.Divisors n → Prop) :=
  fun h => Relations.Eq.not_has_greatest (S := Divisors 4) (h 4)

theorem subsets_have_least :
    ¬ ∀ (n : ℕ) [NeZero n], Endorelation.SubsetsHaveLeast ((· = ·) : Odbas.Divisors n → Odbas.Divisors n → Prop) :=
  fun h => Relations.Eq.not_subsets_have_least (S := Divisors 4) (h 4)

theorem set_like :
    ∀ (n : ℕ) [NeZero n], Endorelation.SetLike ((· = ·) : Odbas.Divisors n → Odbas.Divisors n → Prop) :=
  fun n _ => Endorelation.setLike _

end endorelation.divisors.eq
