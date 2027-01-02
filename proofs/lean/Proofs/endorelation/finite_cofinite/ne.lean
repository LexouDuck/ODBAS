import Odbas
import Odbas.Between
import Odbas.Complete
import Odbas.FiniteCofinite
import Odbas.FiniteCofiniteFacts
import Odbas.Moves

/-! (FC(ℕ), ≠) -/

namespace endorelation.finite_cofinite.ne
open Odbas

theorem universal :
    ¬ Endorelation.Universal ((· ≠ ·) : Odbas.FiniteCofinite → Odbas.FiniteCofinite → Prop) :=
  Relations.Ne.not_universal

theorem empty : ¬ Endorelation.Empty ((· ≠ ·) : Odbas.FiniteCofinite → Odbas.FiniteCofinite → Prop) :=
  have : Nontrivial FiniteCofinite := ⟨⊥, ⊤, FiniteCofinite.ne⟩; Relations.Ne.not_empty

theorem identity :
    ¬ Endorelation.Identity ((· ≠ ·) : Odbas.FiniteCofinite → Odbas.FiniteCofinite → Prop) :=
  Relations.Ne.not_identity

theorem anti_identity :
    Endorelation.AntiIdentity ((· ≠ ·) : Odbas.FiniteCofinite → Odbas.FiniteCofinite → Prop) :=
  Relations.Ne.anti_identity

theorem reflexive :
    ¬ Endorelation.Reflexive ((· ≠ ·) : Odbas.FiniteCofinite → Odbas.FiniteCofinite → Prop) :=
  Relations.Ne.not_reflexive

theorem anti_reflexive :
    Endorelation.AntiReflexive ((· ≠ ·) : Odbas.FiniteCofinite → Odbas.FiniteCofinite → Prop) :=
  Relations.Ne.anti_reflexive

theorem coreflexive :
    ¬ Endorelation.Coreflexive ((· ≠ ·) : Odbas.FiniteCofinite → Odbas.FiniteCofinite → Prop) :=
  have : Nontrivial FiniteCofinite := ⟨⊥, ⊤, FiniteCofinite.ne⟩; Relations.Ne.not_coreflexive

theorem anti_coreflexive :
    Endorelation.AntiCoreflexive ((· ≠ ·) : Odbas.FiniteCofinite → Odbas.FiniteCofinite → Prop) :=
  Relations.Ne.anti_coreflexive

theorem left_quasi_reflexive :
    ¬ Endorelation.LeftQuasiReflexive ((· ≠ ·) : Odbas.FiniteCofinite → Odbas.FiniteCofinite → Prop) :=
  have : Nontrivial FiniteCofinite := ⟨⊥, ⊤, FiniteCofinite.ne⟩; Relations.Ne.not_left_quasi_reflexive

theorem right_quasi_reflexive :
    ¬ Endorelation.RightQuasiReflexive ((· ≠ ·) : Odbas.FiniteCofinite → Odbas.FiniteCofinite → Prop) :=
  have : Nontrivial FiniteCofinite := ⟨⊥, ⊤, FiniteCofinite.ne⟩; Relations.Ne.not_right_quasi_reflexive

theorem symmetric :
    Endorelation.Symmetric ((· ≠ ·) : Odbas.FiniteCofinite → Odbas.FiniteCofinite → Prop) :=
  Relations.Ne.symmetric

theorem asymmetric :
    ¬ Endorelation.Asymmetric ((· ≠ ·) : Odbas.FiniteCofinite → Odbas.FiniteCofinite → Prop) :=
  have : Nontrivial FiniteCofinite := ⟨⊥, ⊤, FiniteCofinite.ne⟩; Relations.Ne.not_asymmetric

theorem anti_symmetric :
    ¬ Endorelation.AntiSymmetric ((· ≠ ·) : Odbas.FiniteCofinite → Odbas.FiniteCofinite → Prop) :=
  have : Nontrivial FiniteCofinite := ⟨⊥, ⊤, FiniteCofinite.ne⟩; Relations.Ne.not_anti_symmetric

theorem anti_asymmetric :
    Endorelation.AntiAsymmetric ((· ≠ ·) : Odbas.FiniteCofinite → Odbas.FiniteCofinite → Prop) :=
  Relations.Ne.anti_asymmetric

theorem transitive :
    ¬ Endorelation.Transitive ((· ≠ ·) : Odbas.FiniteCofinite → Odbas.FiniteCofinite → Prop) :=
  have : Nontrivial FiniteCofinite := ⟨⊥, ⊤, FiniteCofinite.ne⟩; Relations.Ne.not_transitive

theorem anti_transitive :
    ¬ Endorelation.AntiTransitive ((· ≠ ·) : Odbas.FiniteCofinite → Odbas.FiniteCofinite → Prop) :=
  have : Relations.Three FiniteCofinite := ⟨⊥, FiniteCofinite.single 0, ⊤, (FiniteCofinite.single_ne_bot 0).symm, FiniteCofinite.ne, FiniteCofinite.single_ne_top 0⟩; Relations.Ne.not_anti_transitive

theorem cotransitive :
    Endorelation.Cotransitive ((· ≠ ·) : Odbas.FiniteCofinite → Odbas.FiniteCofinite → Prop) :=
  Relations.Ne.cotransitive

theorem quasi_transitive :
    Endorelation.QuasiTransitive ((· ≠ ·) : Odbas.FiniteCofinite → Odbas.FiniteCofinite → Prop) :=
  Relations.Ne.quasi_transitive

theorem transitivity_of_incomparability :
    Endorelation.TransitivityOfIncomparability ((· ≠ ·) : Odbas.FiniteCofinite → Odbas.FiniteCofinite → Prop) :=
  Relations.Ne.transitivity_of_incomparability

theorem well_founded :
    ¬ Endorelation.WellFounded ((· ≠ ·) : Odbas.FiniteCofinite → Odbas.FiniteCofinite → Prop) :=
  have : Nontrivial FiniteCofinite := ⟨⊥, ⊤, FiniteCofinite.ne⟩; Relations.Ne.not_well_founded

theorem left_total :
    Endorelation.LeftTotal ((· ≠ ·) : Odbas.FiniteCofinite → Odbas.FiniteCofinite → Prop) :=
  have : Nontrivial FiniteCofinite := ⟨⊥, ⊤, FiniteCofinite.ne⟩; Relations.Ne.left_total

theorem right_total :
    Endorelation.RightTotal ((· ≠ ·) : Odbas.FiniteCofinite → Odbas.FiniteCofinite → Prop) :=
  have : Nontrivial FiniteCofinite := ⟨⊥, ⊤, FiniteCofinite.ne⟩; Relations.Ne.right_total

theorem left_unique :
    ¬ Endorelation.LeftUnique ((· ≠ ·) : Odbas.FiniteCofinite → Odbas.FiniteCofinite → Prop) :=
  have : Relations.Three FiniteCofinite := ⟨⊥, FiniteCofinite.single 0, ⊤, (FiniteCofinite.single_ne_bot 0).symm, FiniteCofinite.ne, FiniteCofinite.single_ne_top 0⟩; Relations.Ne.not_left_unique

theorem right_unique :
    ¬ Endorelation.RightUnique ((· ≠ ·) : Odbas.FiniteCofinite → Odbas.FiniteCofinite → Prop) :=
  have : Relations.Three FiniteCofinite := ⟨⊥, FiniteCofinite.single 0, ⊤, (FiniteCofinite.single_ne_bot 0).symm, FiniteCofinite.ne, FiniteCofinite.single_ne_top 0⟩; Relations.Ne.not_right_unique

theorem left_euclidean :
    ¬ Endorelation.LeftEuclidean ((· ≠ ·) : Odbas.FiniteCofinite → Odbas.FiniteCofinite → Prop) :=
  have : Nontrivial FiniteCofinite := ⟨⊥, ⊤, FiniteCofinite.ne⟩; Relations.Ne.not_left_euclidean

theorem right_euclidean :
    ¬ Endorelation.RightEuclidean ((· ≠ ·) : Odbas.FiniteCofinite → Odbas.FiniteCofinite → Prop) :=
  have : Nontrivial FiniteCofinite := ⟨⊥, ⊤, FiniteCofinite.ne⟩; Relations.Ne.not_right_euclidean

theorem difunctional :
    ¬ Endorelation.Difunctional ((· ≠ ·) : Odbas.FiniteCofinite → Odbas.FiniteCofinite → Prop) :=
  have : Relations.Three FiniteCofinite := ⟨⊥, FiniteCofinite.single 0, ⊤, (FiniteCofinite.single_ne_bot 0).symm, FiniteCofinite.ne, FiniteCofinite.single_ne_top 0⟩; Relations.Ne.not_difunctional

theorem downward_directed :
    Endorelation.DownwardDirected ((· ≠ ·) : Odbas.FiniteCofinite → Odbas.FiniteCofinite → Prop) :=
  have : Relations.Three FiniteCofinite := ⟨⊥, FiniteCofinite.single 0, ⊤, (FiniteCofinite.single_ne_bot 0).symm, FiniteCofinite.ne, FiniteCofinite.single_ne_top 0⟩; Relations.Ne.downward_directed

theorem upward_directed :
    Endorelation.UpwardDirected ((· ≠ ·) : Odbas.FiniteCofinite → Odbas.FiniteCofinite → Prop) :=
  have : Relations.Three FiniteCofinite := ⟨⊥, FiniteCofinite.single 0, ⊤, (FiniteCofinite.single_ne_bot 0).symm, FiniteCofinite.ne, FiniteCofinite.single_ne_top 0⟩; Relations.Ne.upward_directed

theorem dense : Endorelation.Dense ((· ≠ ·) : Odbas.FiniteCofinite → Odbas.FiniteCofinite → Prop) :=
  have : Relations.Three FiniteCofinite := ⟨⊥, FiniteCofinite.single 0, ⊤, (FiniteCofinite.single_ne_bot 0).symm, FiniteCofinite.ne, FiniteCofinite.single_ne_top 0⟩; Relations.Ne.dense

theorem locally_finite :
    ¬ Endorelation.LocallyFinite ((· ≠ ·) : Odbas.FiniteCofinite → Odbas.FiniteCofinite → Prop) :=
  have : Infinite FiniteCofinite := Infinite.of_injective FiniteCofinite.single fun _ _ h => FiniteCofinite.single_le.mp h.le; Between.ne

theorem complete :
    Endorelation.Complete ((· ≠ ·) : Odbas.FiniteCofinite → Odbas.FiniteCofinite → Prop) :=
  Relations.Ne.complete

theorem comparable :
    ¬ Endorelation.Comparable ((· ≠ ·) : Odbas.FiniteCofinite → Odbas.FiniteCofinite → Prop) :=
  Relations.Ne.not_comparable

theorem incomparable :
    ¬ Endorelation.Incomparable ((· ≠ ·) : Odbas.FiniteCofinite → Odbas.FiniteCofinite → Prop) :=
  have : Nontrivial FiniteCofinite := ⟨⊥, ⊤, FiniteCofinite.ne⟩; Relations.Ne.not_incomparable

theorem trichotomous :
    ¬ Endorelation.Trichotomous ((· ≠ ·) : Odbas.FiniteCofinite → Odbas.FiniteCofinite → Prop) :=
  have : Nontrivial FiniteCofinite := ⟨⊥, ⊤, FiniteCofinite.ne⟩; Relations.Ne.not_trichotomous

theorem set_like :
    Endorelation.SetLike ((· ≠ ·) : Odbas.FiniteCofinite → Odbas.FiniteCofinite → Prop) :=
  Endorelation.setLike _

theorem ferrers :
    ¬ Endorelation.Ferrers ((· ≠ ·) : Odbas.FiniteCofinite → Odbas.FiniteCofinite → Prop) :=
  have : Nontrivial FiniteCofinite := ⟨⊥, ⊤, FiniteCofinite.ne⟩; Relations.Ne.not_ferrers

theorem semitransitive :
    ¬ Endorelation.Semitransitive ((· ≠ ·) : Odbas.FiniteCofinite → Odbas.FiniteCofinite → Prop) :=
  have : Nontrivial FiniteCofinite := ⟨⊥, ⊤, FiniteCofinite.ne⟩; Relations.Ne.not_semitransitive

theorem has_increasing_pair :
    ¬ Endorelation.HasIncreasingPair ((· ≠ ·) : Odbas.FiniteCofinite → Odbas.FiniteCofinite → Prop) :=
  Relations.Ne.not_has_increasing_pair

theorem has_least :
    ¬ Endorelation.HasLeast ((· ≠ ·) : Odbas.FiniteCofinite → Odbas.FiniteCofinite → Prop) :=
  Relations.Ne.not_has_least

theorem has_greatest :
    ¬ Endorelation.HasGreatest ((· ≠ ·) : Odbas.FiniteCofinite → Odbas.FiniteCofinite → Prop) :=
  Relations.Ne.not_has_greatest

theorem subsets_have_least :
    ¬ Endorelation.SubsetsHaveLeast ((· ≠ ·) : Odbas.FiniteCofinite → Odbas.FiniteCofinite → Prop) :=
  Relations.Ne.not_subsets_have_least

end endorelation.finite_cofinite.ne
