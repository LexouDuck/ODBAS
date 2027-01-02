import Odbas
import Odbas.Between
import Odbas.Complete
import Odbas.FiniteCofinite
import Odbas.FiniteCofiniteFacts
import Odbas.Moves

/-! (FC(ℕ), =) -/

namespace endorelation.finite_cofinite.eq
open Odbas

theorem universal :
    ¬ Endorelation.Universal ((· = ·) : Odbas.FiniteCofinite → Odbas.FiniteCofinite → Prop) :=
  have : Nontrivial FiniteCofinite := ⟨⊥, ⊤, FiniteCofinite.ne⟩; Relations.Eq.not_universal

theorem empty : ¬ Endorelation.Empty ((· = ·) : Odbas.FiniteCofinite → Odbas.FiniteCofinite → Prop) :=
  Relations.Eq.not_empty

theorem identity :
    Endorelation.Identity ((· = ·) : Odbas.FiniteCofinite → Odbas.FiniteCofinite → Prop) :=
  Relations.Eq.identity

theorem anti_identity :
    ¬ Endorelation.AntiIdentity ((· = ·) : Odbas.FiniteCofinite → Odbas.FiniteCofinite → Prop) :=
  Relations.Eq.not_anti_identity

theorem reflexive :
    Endorelation.Reflexive ((· = ·) : Odbas.FiniteCofinite → Odbas.FiniteCofinite → Prop) :=
  Relations.Eq.reflexive

theorem anti_reflexive :
    ¬ Endorelation.AntiReflexive ((· = ·) : Odbas.FiniteCofinite → Odbas.FiniteCofinite → Prop) :=
  Relations.Eq.not_anti_reflexive

theorem coreflexive :
    Endorelation.Coreflexive ((· = ·) : Odbas.FiniteCofinite → Odbas.FiniteCofinite → Prop) :=
  Relations.Eq.coreflexive

theorem anti_coreflexive :
    ¬ Endorelation.AntiCoreflexive ((· = ·) : Odbas.FiniteCofinite → Odbas.FiniteCofinite → Prop) :=
  Relations.Eq.not_anti_coreflexive

theorem left_quasi_reflexive :
    Endorelation.LeftQuasiReflexive ((· = ·) : Odbas.FiniteCofinite → Odbas.FiniteCofinite → Prop) :=
  Relations.Eq.left_quasi_reflexive

theorem right_quasi_reflexive :
    Endorelation.RightQuasiReflexive ((· = ·) : Odbas.FiniteCofinite → Odbas.FiniteCofinite → Prop) :=
  Relations.Eq.right_quasi_reflexive

theorem symmetric :
    Endorelation.Symmetric ((· = ·) : Odbas.FiniteCofinite → Odbas.FiniteCofinite → Prop) :=
  Relations.Eq.symmetric

theorem asymmetric :
    ¬ Endorelation.Asymmetric ((· = ·) : Odbas.FiniteCofinite → Odbas.FiniteCofinite → Prop) :=
  Relations.Eq.not_asymmetric

theorem anti_symmetric :
    Endorelation.AntiSymmetric ((· = ·) : Odbas.FiniteCofinite → Odbas.FiniteCofinite → Prop) :=
  Relations.Eq.anti_symmetric

theorem anti_asymmetric :
    ¬ Endorelation.AntiAsymmetric ((· = ·) : Odbas.FiniteCofinite → Odbas.FiniteCofinite → Prop) :=
  Relations.Eq.not_anti_asymmetric

theorem transitive :
    Endorelation.Transitive ((· = ·) : Odbas.FiniteCofinite → Odbas.FiniteCofinite → Prop) :=
  Relations.Eq.transitive

theorem anti_transitive :
    ¬ Endorelation.AntiTransitive ((· = ·) : Odbas.FiniteCofinite → Odbas.FiniteCofinite → Prop) :=
  Relations.Eq.not_anti_transitive

theorem cotransitive :
    ¬ Endorelation.Cotransitive ((· = ·) : Odbas.FiniteCofinite → Odbas.FiniteCofinite → Prop) :=
  have : Nontrivial FiniteCofinite := ⟨⊥, ⊤, FiniteCofinite.ne⟩; Relations.Eq.not_cotransitive

theorem quasi_transitive :
    Endorelation.QuasiTransitive ((· = ·) : Odbas.FiniteCofinite → Odbas.FiniteCofinite → Prop) :=
  Relations.Eq.quasi_transitive

theorem transitivity_of_incomparability :
    ¬ Endorelation.TransitivityOfIncomparability ((· = ·) : Odbas.FiniteCofinite → Odbas.FiniteCofinite → Prop) :=
  have : Nontrivial FiniteCofinite := ⟨⊥, ⊤, FiniteCofinite.ne⟩; Relations.Eq.not_transitivity_of_incomparability

theorem well_founded :
    ¬ Endorelation.WellFounded ((· = ·) : Odbas.FiniteCofinite → Odbas.FiniteCofinite → Prop) :=
  Relations.Eq.not_well_founded

theorem left_total :
    Endorelation.LeftTotal ((· = ·) : Odbas.FiniteCofinite → Odbas.FiniteCofinite → Prop) :=
  Relations.Eq.left_total

theorem right_total :
    Endorelation.RightTotal ((· = ·) : Odbas.FiniteCofinite → Odbas.FiniteCofinite → Prop) :=
  Relations.Eq.right_total

theorem left_unique :
    Endorelation.LeftUnique ((· = ·) : Odbas.FiniteCofinite → Odbas.FiniteCofinite → Prop) :=
  Relations.Eq.left_unique

theorem right_unique :
    Endorelation.RightUnique ((· = ·) : Odbas.FiniteCofinite → Odbas.FiniteCofinite → Prop) :=
  Relations.Eq.right_unique

theorem left_euclidean :
    Endorelation.LeftEuclidean ((· = ·) : Odbas.FiniteCofinite → Odbas.FiniteCofinite → Prop) :=
  Relations.Eq.left_euclidean

theorem right_euclidean :
    Endorelation.RightEuclidean ((· = ·) : Odbas.FiniteCofinite → Odbas.FiniteCofinite → Prop) :=
  Relations.Eq.right_euclidean

theorem difunctional :
    Endorelation.Difunctional ((· = ·) : Odbas.FiniteCofinite → Odbas.FiniteCofinite → Prop) :=
  Relations.Eq.difunctional

theorem downward_directed :
    ¬ Endorelation.DownwardDirected ((· = ·) : Odbas.FiniteCofinite → Odbas.FiniteCofinite → Prop) :=
  have : Nontrivial FiniteCofinite := ⟨⊥, ⊤, FiniteCofinite.ne⟩; Relations.Eq.not_downward_directed

theorem upward_directed :
    ¬ Endorelation.UpwardDirected ((· = ·) : Odbas.FiniteCofinite → Odbas.FiniteCofinite → Prop) :=
  have : Nontrivial FiniteCofinite := ⟨⊥, ⊤, FiniteCofinite.ne⟩; Relations.Eq.not_upward_directed

theorem dense : Endorelation.Dense ((· = ·) : Odbas.FiniteCofinite → Odbas.FiniteCofinite → Prop) :=
  Relations.Eq.dense

theorem complete :
    ¬ Endorelation.Complete ((· = ·) : Odbas.FiniteCofinite → Odbas.FiniteCofinite → Prop) :=
  have : Nontrivial FiniteCofinite := ⟨⊥, ⊤, FiniteCofinite.ne⟩; Relations.Eq.not_complete

theorem comparable :
    ¬ Endorelation.Comparable ((· = ·) : Odbas.FiniteCofinite → Odbas.FiniteCofinite → Prop) :=
  have : Nontrivial FiniteCofinite := ⟨⊥, ⊤, FiniteCofinite.ne⟩; Relations.Eq.not_comparable

theorem incomparable :
    ¬ Endorelation.Incomparable ((· = ·) : Odbas.FiniteCofinite → Odbas.FiniteCofinite → Prop) :=
  Relations.Eq.not_incomparable

theorem trichotomous :
    ¬ Endorelation.Trichotomous ((· = ·) : Odbas.FiniteCofinite → Odbas.FiniteCofinite → Prop) :=
  Relations.Eq.not_trichotomous

theorem set_like :
    Endorelation.SetLike ((· = ·) : Odbas.FiniteCofinite → Odbas.FiniteCofinite → Prop) :=
  Endorelation.setLike _

theorem ferrers :
    ¬ Endorelation.Ferrers ((· = ·) : Odbas.FiniteCofinite → Odbas.FiniteCofinite → Prop) :=
  have : Nontrivial FiniteCofinite := ⟨⊥, ⊤, FiniteCofinite.ne⟩; Relations.Eq.not_ferrers

theorem semitransitive :
    ¬ Endorelation.Semitransitive ((· = ·) : Odbas.FiniteCofinite → Odbas.FiniteCofinite → Prop) :=
  have : Nontrivial FiniteCofinite := ⟨⊥, ⊤, FiniteCofinite.ne⟩; Relations.Eq.not_semitransitive

theorem has_increasing_pair :
    ¬ Endorelation.HasIncreasingPair ((· = ·) : Odbas.FiniteCofinite → Odbas.FiniteCofinite → Prop) :=
  have : Infinite FiniteCofinite := Infinite.of_injective FiniteCofinite.single fun _ _ h => FiniteCofinite.single_le.mp h.le; Relations.Eq.not_has_increasing_pair

theorem has_least :
    ¬ Endorelation.HasLeast ((· = ·) : Odbas.FiniteCofinite → Odbas.FiniteCofinite → Prop) :=
  have : Nontrivial FiniteCofinite := ⟨⊥, ⊤, FiniteCofinite.ne⟩; Relations.Eq.not_has_least

theorem has_greatest :
    ¬ Endorelation.HasGreatest ((· = ·) : Odbas.FiniteCofinite → Odbas.FiniteCofinite → Prop) :=
  have : Nontrivial FiniteCofinite := ⟨⊥, ⊤, FiniteCofinite.ne⟩; Relations.Eq.not_has_greatest

theorem subsets_have_least :
    ¬ Endorelation.SubsetsHaveLeast ((· = ·) : Odbas.FiniteCofinite → Odbas.FiniteCofinite → Prop) :=
  have : Nontrivial FiniteCofinite := ⟨⊥, ⊤, FiniteCofinite.ne⟩; Relations.Eq.not_subsets_have_least

end endorelation.finite_cofinite.eq
