import Mathlib.Tactic.NormNum.Prime
import Odbas.Groups
import Odbas.Prufer
import Odbas.Relations
import Odbas.Sizes

/-! (ℤ(p^{∞}), =) -/

namespace endorelation.prufer.eq
open Odbas

theorem universal :
    ∀ (p : ℕ) [Fact p.Prime], ¬ Endorelation.Universal ((· = ·) : Odbas.Prufer p → Odbas.Prufer p → Prop) :=
  fun p _ => Relations.Eq.not_universal

theorem empty :
    ∀ (p : ℕ) [Fact p.Prime], ¬ Endorelation.Empty ((· = ·) : Odbas.Prufer p → Odbas.Prufer p → Prop) :=
  fun p _ => Relations.Eq.not_empty

theorem identity :
    ∀ (p : ℕ) [Fact p.Prime], Endorelation.Identity ((· = ·) : Odbas.Prufer p → Odbas.Prufer p → Prop) :=
  fun p _ => Relations.Eq.identity

theorem anti_identity :
    ∀ (p : ℕ) [Fact p.Prime], ¬ Endorelation.AntiIdentity ((· = ·) : Odbas.Prufer p → Odbas.Prufer p → Prop) :=
  fun p _ => Relations.Eq.not_anti_identity

theorem reflexive :
    ∀ (p : ℕ) [Fact p.Prime], Endorelation.Reflexive ((· = ·) : Odbas.Prufer p → Odbas.Prufer p → Prop) :=
  fun p _ => Relations.Eq.reflexive

theorem anti_reflexive :
    ∀ (p : ℕ) [Fact p.Prime], ¬ Endorelation.AntiReflexive ((· = ·) : Odbas.Prufer p → Odbas.Prufer p → Prop) :=
  fun p _ => Relations.Eq.not_anti_reflexive

theorem coreflexive :
    ∀ (p : ℕ) [Fact p.Prime], Endorelation.Coreflexive ((· = ·) : Odbas.Prufer p → Odbas.Prufer p → Prop) :=
  fun p _ => Relations.Eq.coreflexive

theorem anti_coreflexive :
    ∀ (p : ℕ) [Fact p.Prime], ¬ Endorelation.AntiCoreflexive ((· = ·) : Odbas.Prufer p → Odbas.Prufer p → Prop) :=
  fun p _ => Relations.Eq.not_anti_coreflexive

theorem left_quasi_reflexive :
    ∀ (p : ℕ) [Fact p.Prime], Endorelation.LeftQuasiReflexive ((· = ·) : Odbas.Prufer p → Odbas.Prufer p → Prop) :=
  fun p _ => Relations.Eq.left_quasi_reflexive

theorem right_quasi_reflexive :
    ∀ (p : ℕ) [Fact p.Prime], Endorelation.RightQuasiReflexive ((· = ·) : Odbas.Prufer p → Odbas.Prufer p → Prop) :=
  fun p _ => Relations.Eq.right_quasi_reflexive

theorem symmetric :
    ∀ (p : ℕ) [Fact p.Prime], Endorelation.Symmetric ((· = ·) : Odbas.Prufer p → Odbas.Prufer p → Prop) :=
  fun p _ => Relations.Eq.symmetric

theorem asymmetric :
    ∀ (p : ℕ) [Fact p.Prime], ¬ Endorelation.Asymmetric ((· = ·) : Odbas.Prufer p → Odbas.Prufer p → Prop) :=
  fun p _ => Relations.Eq.not_asymmetric

theorem anti_symmetric :
    ∀ (p : ℕ) [Fact p.Prime], Endorelation.AntiSymmetric ((· = ·) : Odbas.Prufer p → Odbas.Prufer p → Prop) :=
  fun p _ => Relations.Eq.anti_symmetric

theorem anti_asymmetric :
    ∀ (p : ℕ) [Fact p.Prime], ¬ Endorelation.AntiAsymmetric ((· = ·) : Odbas.Prufer p → Odbas.Prufer p → Prop) :=
  fun p _ => Relations.Eq.not_anti_asymmetric

theorem transitive :
    ∀ (p : ℕ) [Fact p.Prime], Endorelation.Transitive ((· = ·) : Odbas.Prufer p → Odbas.Prufer p → Prop) :=
  fun p _ => Relations.Eq.transitive

theorem anti_transitive :
    ∀ (p : ℕ) [Fact p.Prime], ¬ Endorelation.AntiTransitive ((· = ·) : Odbas.Prufer p → Odbas.Prufer p → Prop) :=
  fun p _ => Relations.Eq.not_anti_transitive

theorem cotransitive :
    ∀ (p : ℕ) [Fact p.Prime], ¬ Endorelation.Cotransitive ((· = ·) : Odbas.Prufer p → Odbas.Prufer p → Prop) :=
  fun p _ => Relations.Eq.not_cotransitive

theorem quasi_transitive :
    ∀ (p : ℕ) [Fact p.Prime], Endorelation.QuasiTransitive ((· = ·) : Odbas.Prufer p → Odbas.Prufer p → Prop) :=
  fun p _ => Relations.Eq.quasi_transitive

theorem transitivity_of_incomparability :
    ∀ (p : ℕ) [Fact p.Prime], ¬ Endorelation.TransitivityOfIncomparability ((· = ·) : Odbas.Prufer p → Odbas.Prufer p → Prop) :=
  fun p _ => Relations.Eq.not_transitivity_of_incomparability

theorem well_founded :
    ∀ (p : ℕ) [Fact p.Prime], ¬ Endorelation.WellFounded ((· = ·) : Odbas.Prufer p → Odbas.Prufer p → Prop) :=
  fun p _ => Relations.Eq.not_well_founded

theorem left_total :
    ∀ (p : ℕ) [Fact p.Prime], Endorelation.LeftTotal ((· = ·) : Odbas.Prufer p → Odbas.Prufer p → Prop) :=
  fun p _ => Relations.Eq.left_total

theorem right_total :
    ∀ (p : ℕ) [Fact p.Prime], Endorelation.RightTotal ((· = ·) : Odbas.Prufer p → Odbas.Prufer p → Prop) :=
  fun p _ => Relations.Eq.right_total

theorem left_unique :
    ∀ (p : ℕ) [Fact p.Prime], Endorelation.LeftUnique ((· = ·) : Odbas.Prufer p → Odbas.Prufer p → Prop) :=
  fun p _ => Relations.Eq.left_unique

theorem right_unique :
    ∀ (p : ℕ) [Fact p.Prime], Endorelation.RightUnique ((· = ·) : Odbas.Prufer p → Odbas.Prufer p → Prop) :=
  fun p _ => Relations.Eq.right_unique

theorem left_euclidean :
    ∀ (p : ℕ) [Fact p.Prime], Endorelation.LeftEuclidean ((· = ·) : Odbas.Prufer p → Odbas.Prufer p → Prop) :=
  fun p _ => Relations.Eq.left_euclidean

theorem right_euclidean :
    ∀ (p : ℕ) [Fact p.Prime], Endorelation.RightEuclidean ((· = ·) : Odbas.Prufer p → Odbas.Prufer p → Prop) :=
  fun p _ => Relations.Eq.right_euclidean

theorem downward_directed :
    ∀ (p : ℕ) [Fact p.Prime], ¬ Endorelation.DownwardDirected ((· = ·) : Odbas.Prufer p → Odbas.Prufer p → Prop) :=
  fun p _ => Relations.Eq.not_downward_directed

theorem upward_directed :
    ∀ (p : ℕ) [Fact p.Prime], ¬ Endorelation.UpwardDirected ((· = ·) : Odbas.Prufer p → Odbas.Prufer p → Prop) :=
  fun p _ => Relations.Eq.not_upward_directed

theorem difunctional :
    ∀ (p : ℕ) [Fact p.Prime], Endorelation.Difunctional ((· = ·) : Odbas.Prufer p → Odbas.Prufer p → Prop) :=
  fun p _ => Relations.Eq.difunctional

theorem dense :
    ∀ (p : ℕ) [Fact p.Prime], Endorelation.Dense ((· = ·) : Odbas.Prufer p → Odbas.Prufer p → Prop) :=
  fun p _ => Relations.Eq.dense

theorem complete :
    ∀ (p : ℕ) [Fact p.Prime], ¬ Endorelation.Complete ((· = ·) : Odbas.Prufer p → Odbas.Prufer p → Prop) :=
  fun p _ => Relations.Eq.not_complete

theorem comparable :
    ∀ (p : ℕ) [Fact p.Prime], ¬ Endorelation.Comparable ((· = ·) : Odbas.Prufer p → Odbas.Prufer p → Prop) :=
  fun p _ => Relations.Eq.not_comparable

theorem incomparable :
    ∀ (p : ℕ) [Fact p.Prime], ¬ Endorelation.Incomparable ((· = ·) : Odbas.Prufer p → Odbas.Prufer p → Prop) :=
  fun p _ => Relations.Eq.not_incomparable

theorem trichotomous :
    ∀ (p : ℕ) [Fact p.Prime], ¬ Endorelation.Trichotomous ((· = ·) : Odbas.Prufer p → Odbas.Prufer p → Prop) :=
  fun p _ => Relations.Eq.not_trichotomous

theorem ferrers :
    ∀ (p : ℕ) [Fact p.Prime], ¬ Endorelation.Ferrers ((· = ·) : Odbas.Prufer p → Odbas.Prufer p → Prop) :=
  fun p _ => Relations.Eq.not_ferrers

theorem semitransitive :
    ∀ (p : ℕ) [Fact p.Prime], ¬ Endorelation.Semitransitive ((· = ·) : Odbas.Prufer p → Odbas.Prufer p → Prop) :=
  fun p _ => Relations.Eq.not_semitransitive

theorem has_increasing_pair :
    ∀ (p : ℕ) [Fact p.Prime], ¬ Endorelation.HasIncreasingPair ((· = ·) : Odbas.Prufer p → Odbas.Prufer p → Prop) :=
  fun p _ => Relations.Eq.not_has_increasing_pair

theorem has_least :
    ∀ (p : ℕ) [Fact p.Prime], ¬ Endorelation.HasLeast ((· = ·) : Odbas.Prufer p → Odbas.Prufer p → Prop) :=
  fun p _ => Relations.Eq.not_has_least

theorem has_greatest :
    ∀ (p : ℕ) [Fact p.Prime], ¬ Endorelation.HasGreatest ((· = ·) : Odbas.Prufer p → Odbas.Prufer p → Prop) :=
  fun p _ => Relations.Eq.not_has_greatest

theorem subsets_have_least :
    ∀ (p : ℕ) [Fact p.Prime], ¬ Endorelation.SubsetsHaveLeast ((· = ·) : Odbas.Prufer p → Odbas.Prufer p → Prop) :=
  fun p _ => Relations.Eq.not_subsets_have_least

theorem set_like :
    ∀ (p : ℕ) [Fact p.Prime], Endorelation.SetLike ((· = ·) : Odbas.Prufer p → Odbas.Prufer p → Prop) :=
  fun p _ => Endorelation.setLike _

end endorelation.prufer.eq
