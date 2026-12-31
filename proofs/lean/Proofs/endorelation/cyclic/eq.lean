import Mathlib.Data.Fintype.Pi
import Mathlib.Data.ZMod.Basic
import Odbas.Relations

/-! (Cₙ, =) -/

namespace endorelation.cyclic.eq
open Odbas

private instance : Relations.Three (ZMod 3) := ⟨⟨0, 1, 2, by decide⟩⟩

theorem universal :
    ¬ ∀ (n : ℕ) [NeZero n], Endorelation.Universal ((· = ·) : ZMod n → ZMod n → Prop) :=
  fun h => Relations.Eq.not_universal (S := ZMod 3) (h 3)

theorem empty : ∀ (n : ℕ) [NeZero n], ¬ Endorelation.Empty ((· = ·) : ZMod n → ZMod n → Prop) :=
  fun n _ => Relations.Eq.not_empty

theorem identity :
    ∀ (n : ℕ) [NeZero n], Endorelation.Identity ((· = ·) : ZMod n → ZMod n → Prop) :=
  fun n _ => Relations.Eq.identity

theorem anti_identity :
    ∀ (n : ℕ) [NeZero n], ¬ Endorelation.AntiIdentity ((· = ·) : ZMod n → ZMod n → Prop) :=
  fun n _ => Relations.Eq.not_anti_identity

theorem reflexive :
    ∀ (n : ℕ) [NeZero n], Endorelation.Reflexive ((· = ·) : ZMod n → ZMod n → Prop) :=
  fun n _ => Relations.Eq.reflexive

theorem anti_reflexive :
    ∀ (n : ℕ) [NeZero n], ¬ Endorelation.AntiReflexive ((· = ·) : ZMod n → ZMod n → Prop) :=
  fun n _ => Relations.Eq.not_anti_reflexive

theorem coreflexive :
    ∀ (n : ℕ) [NeZero n], Endorelation.Coreflexive ((· = ·) : ZMod n → ZMod n → Prop) :=
  fun n _ => Relations.Eq.coreflexive

theorem anti_coreflexive :
    ∀ (n : ℕ) [NeZero n], ¬ Endorelation.AntiCoreflexive ((· = ·) : ZMod n → ZMod n → Prop) :=
  fun n _ => Relations.Eq.not_anti_coreflexive

theorem left_quasi_reflexive :
    ∀ (n : ℕ) [NeZero n], Endorelation.LeftQuasiReflexive ((· = ·) : ZMod n → ZMod n → Prop) :=
  fun n _ => Relations.Eq.left_quasi_reflexive

theorem right_quasi_reflexive :
    ∀ (n : ℕ) [NeZero n], Endorelation.RightQuasiReflexive ((· = ·) : ZMod n → ZMod n → Prop) :=
  fun n _ => Relations.Eq.right_quasi_reflexive

theorem symmetric :
    ∀ (n : ℕ) [NeZero n], Endorelation.Symmetric ((· = ·) : ZMod n → ZMod n → Prop) :=
  fun n _ => Relations.Eq.symmetric

theorem asymmetric :
    ∀ (n : ℕ) [NeZero n], ¬ Endorelation.Asymmetric ((· = ·) : ZMod n → ZMod n → Prop) :=
  fun n _ => Relations.Eq.not_asymmetric

theorem anti_symmetric :
    ∀ (n : ℕ) [NeZero n], Endorelation.AntiSymmetric ((· = ·) : ZMod n → ZMod n → Prop) :=
  fun n _ => Relations.Eq.anti_symmetric

theorem anti_asymmetric :
    ∀ (n : ℕ) [NeZero n], ¬ Endorelation.AntiAsymmetric ((· = ·) : ZMod n → ZMod n → Prop) :=
  fun n _ => Relations.Eq.not_anti_asymmetric

theorem transitive :
    ∀ (n : ℕ) [NeZero n], Endorelation.Transitive ((· = ·) : ZMod n → ZMod n → Prop) :=
  fun n _ => Relations.Eq.transitive

theorem anti_transitive :
    ∀ (n : ℕ) [NeZero n], ¬ Endorelation.AntiTransitive ((· = ·) : ZMod n → ZMod n → Prop) :=
  fun n _ => Relations.Eq.not_anti_transitive

theorem cotransitive :
    ¬ ∀ (n : ℕ) [NeZero n], Endorelation.Cotransitive ((· = ·) : ZMod n → ZMod n → Prop) :=
  fun h => Relations.Eq.not_cotransitive (S := ZMod 3) (h 3)

theorem quasi_transitive :
    ∀ (n : ℕ) [NeZero n], Endorelation.QuasiTransitive ((· = ·) : ZMod n → ZMod n → Prop) :=
  fun n _ => Relations.Eq.quasi_transitive

theorem transitivity_of_incomparability :
    ¬ ∀ (n : ℕ) [NeZero n], Endorelation.TransitivityOfIncomparability ((· = ·) : ZMod n → ZMod n → Prop) :=
  fun h => Relations.Eq.not_transitivity_of_incomparability (S := ZMod 3) (h 3)

theorem well_founded :
    ∀ (n : ℕ) [NeZero n], ¬ Endorelation.WellFounded ((· = ·) : ZMod n → ZMod n → Prop) :=
  fun n _ => Relations.Eq.not_well_founded

theorem left_total :
    ∀ (n : ℕ) [NeZero n], Endorelation.LeftTotal ((· = ·) : ZMod n → ZMod n → Prop) :=
  fun n _ => Relations.Eq.left_total

theorem right_total :
    ∀ (n : ℕ) [NeZero n], Endorelation.RightTotal ((· = ·) : ZMod n → ZMod n → Prop) :=
  fun n _ => Relations.Eq.right_total

theorem left_unique :
    ∀ (n : ℕ) [NeZero n], Endorelation.LeftUnique ((· = ·) : ZMod n → ZMod n → Prop) :=
  fun n _ => Relations.Eq.left_unique

theorem right_unique :
    ∀ (n : ℕ) [NeZero n], Endorelation.RightUnique ((· = ·) : ZMod n → ZMod n → Prop) :=
  fun n _ => Relations.Eq.right_unique

theorem left_euclidean :
    ∀ (n : ℕ) [NeZero n], Endorelation.LeftEuclidean ((· = ·) : ZMod n → ZMod n → Prop) :=
  fun n _ => Relations.Eq.left_euclidean

theorem right_euclidean :
    ∀ (n : ℕ) [NeZero n], Endorelation.RightEuclidean ((· = ·) : ZMod n → ZMod n → Prop) :=
  fun n _ => Relations.Eq.right_euclidean

theorem downward_directed :
    ¬ ∀ (n : ℕ) [NeZero n], Endorelation.DownwardDirected ((· = ·) : ZMod n → ZMod n → Prop) :=
  fun h => Relations.Eq.not_downward_directed (S := ZMod 3) (h 3)

theorem upward_directed :
    ¬ ∀ (n : ℕ) [NeZero n], Endorelation.UpwardDirected ((· = ·) : ZMod n → ZMod n → Prop) :=
  fun h => Relations.Eq.not_upward_directed (S := ZMod 3) (h 3)

theorem difunctional :
    ∀ (n : ℕ) [NeZero n], Endorelation.Difunctional ((· = ·) : ZMod n → ZMod n → Prop) :=
  fun n _ => Relations.Eq.difunctional

theorem dense : ∀ (n : ℕ) [NeZero n], Endorelation.Dense ((· = ·) : ZMod n → ZMod n → Prop) :=
  fun n _ => Relations.Eq.dense

theorem complete :
    ¬ ∀ (n : ℕ) [NeZero n], Endorelation.Complete ((· = ·) : ZMod n → ZMod n → Prop) :=
  fun h => Relations.Eq.not_complete (S := ZMod 3) (h 3)

theorem comparable :
    ¬ ∀ (n : ℕ) [NeZero n], Endorelation.Comparable ((· = ·) : ZMod n → ZMod n → Prop) :=
  fun h => Relations.Eq.not_comparable (S := ZMod 3) (h 3)

theorem incomparable :
    ∀ (n : ℕ) [NeZero n], ¬ Endorelation.Incomparable ((· = ·) : ZMod n → ZMod n → Prop) :=
  fun n _ => Relations.Eq.not_incomparable

theorem trichotomous :
    ∀ (n : ℕ) [NeZero n], ¬ Endorelation.Trichotomous ((· = ·) : ZMod n → ZMod n → Prop) :=
  fun n _ => Relations.Eq.not_trichotomous

theorem ferrers :
    ¬ ∀ (n : ℕ) [NeZero n], Endorelation.Ferrers ((· = ·) : ZMod n → ZMod n → Prop) :=
  fun h => Relations.Eq.not_ferrers (S := ZMod 3) (h 3)

theorem semitransitive :
    ¬ ∀ (n : ℕ) [NeZero n], Endorelation.Semitransitive ((· = ·) : ZMod n → ZMod n → Prop) :=
  fun h => Relations.Eq.not_semitransitive (S := ZMod 3) (h 3)

theorem has_increasing_pair :
    ∀ (n : ℕ) [NeZero n], Endorelation.HasIncreasingPair ((· = ·) : ZMod n → ZMod n → Prop) :=
  fun n _ => Relations.Eq.has_increasing_pair

theorem has_least :
    ¬ ∀ (n : ℕ) [NeZero n], Endorelation.HasLeast ((· = ·) : ZMod n → ZMod n → Prop) :=
  fun h => Relations.Eq.not_has_least (S := ZMod 3) (h 3)

theorem has_greatest :
    ¬ ∀ (n : ℕ) [NeZero n], Endorelation.HasGreatest ((· = ·) : ZMod n → ZMod n → Prop) :=
  fun h => Relations.Eq.not_has_greatest (S := ZMod 3) (h 3)

theorem subsets_have_least :
    ¬ ∀ (n : ℕ) [NeZero n], Endorelation.SubsetsHaveLeast ((· = ·) : ZMod n → ZMod n → Prop) :=
  fun h => Relations.Eq.not_subsets_have_least (S := ZMod 3) (h 3)

theorem set_like : ∀ (n : ℕ) [NeZero n], Endorelation.SetLike ((· = ·) : ZMod n → ZMod n → Prop) :=
  fun n _ => Endorelation.setLike _

end endorelation.cyclic.eq
