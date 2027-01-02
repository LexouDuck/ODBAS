import Mathlib.Tactic.NormNum.Prime
import Odbas.Between
import Odbas.Groups
import Odbas.Prufer
import Odbas.Relations
import Odbas.Sizes

/-! (ℤ(p^{∞}), ≠) -/

namespace endorelation.prufer.ne
open Odbas

theorem universal :
    ∀ (p : ℕ) [Fact p.Prime], ¬ Endorelation.Universal ((· ≠ ·) : Odbas.Prufer p → Odbas.Prufer p → Prop) :=
  fun p _ => Relations.Ne.not_universal

theorem empty :
    ∀ (p : ℕ) [Fact p.Prime], ¬ Endorelation.Empty ((· ≠ ·) : Odbas.Prufer p → Odbas.Prufer p → Prop) :=
  fun p _ => Relations.Ne.not_empty

theorem identity :
    ∀ (p : ℕ) [Fact p.Prime], ¬ Endorelation.Identity ((· ≠ ·) : Odbas.Prufer p → Odbas.Prufer p → Prop) :=
  fun p _ => Relations.Ne.not_identity

theorem anti_identity :
    ∀ (p : ℕ) [Fact p.Prime], Endorelation.AntiIdentity ((· ≠ ·) : Odbas.Prufer p → Odbas.Prufer p → Prop) :=
  fun p _ => Relations.Ne.anti_identity

theorem reflexive :
    ∀ (p : ℕ) [Fact p.Prime], ¬ Endorelation.Reflexive ((· ≠ ·) : Odbas.Prufer p → Odbas.Prufer p → Prop) :=
  fun p _ => Relations.Ne.not_reflexive

theorem anti_reflexive :
    ∀ (p : ℕ) [Fact p.Prime], Endorelation.AntiReflexive ((· ≠ ·) : Odbas.Prufer p → Odbas.Prufer p → Prop) :=
  fun p _ => Relations.Ne.anti_reflexive

theorem coreflexive :
    ∀ (p : ℕ) [Fact p.Prime], ¬ Endorelation.Coreflexive ((· ≠ ·) : Odbas.Prufer p → Odbas.Prufer p → Prop) :=
  fun p _ => Relations.Ne.not_coreflexive

theorem anti_coreflexive :
    ∀ (p : ℕ) [Fact p.Prime], Endorelation.AntiCoreflexive ((· ≠ ·) : Odbas.Prufer p → Odbas.Prufer p → Prop) :=
  fun p _ => Relations.Ne.anti_coreflexive

theorem left_quasi_reflexive :
    ∀ (p : ℕ) [Fact p.Prime], ¬ Endorelation.LeftQuasiReflexive ((· ≠ ·) : Odbas.Prufer p → Odbas.Prufer p → Prop) :=
  fun p _ => Relations.Ne.not_left_quasi_reflexive

theorem right_quasi_reflexive :
    ∀ (p : ℕ) [Fact p.Prime], ¬ Endorelation.RightQuasiReflexive ((· ≠ ·) : Odbas.Prufer p → Odbas.Prufer p → Prop) :=
  fun p _ => Relations.Ne.not_right_quasi_reflexive

theorem symmetric :
    ∀ (p : ℕ) [Fact p.Prime], Endorelation.Symmetric ((· ≠ ·) : Odbas.Prufer p → Odbas.Prufer p → Prop) :=
  fun p _ => Relations.Ne.symmetric

theorem asymmetric :
    ∀ (p : ℕ) [Fact p.Prime], ¬ Endorelation.Asymmetric ((· ≠ ·) : Odbas.Prufer p → Odbas.Prufer p → Prop) :=
  fun p _ => Relations.Ne.not_asymmetric

theorem anti_symmetric :
    ∀ (p : ℕ) [Fact p.Prime], ¬ Endorelation.AntiSymmetric ((· ≠ ·) : Odbas.Prufer p → Odbas.Prufer p → Prop) :=
  fun p _ => Relations.Ne.not_anti_symmetric

theorem anti_asymmetric :
    ∀ (p : ℕ) [Fact p.Prime], Endorelation.AntiAsymmetric ((· ≠ ·) : Odbas.Prufer p → Odbas.Prufer p → Prop) :=
  fun p _ => Relations.Ne.anti_asymmetric

theorem transitive :
    ∀ (p : ℕ) [Fact p.Prime], ¬ Endorelation.Transitive ((· ≠ ·) : Odbas.Prufer p → Odbas.Prufer p → Prop) :=
  fun p _ => Relations.Ne.not_transitive

theorem anti_transitive :
    ∀ (p : ℕ) [Fact p.Prime], ¬ Endorelation.AntiTransitive ((· ≠ ·) : Odbas.Prufer p → Odbas.Prufer p → Prop) :=
  fun p _ => Relations.Ne.not_anti_transitive

theorem cotransitive :
    ∀ (p : ℕ) [Fact p.Prime], Endorelation.Cotransitive ((· ≠ ·) : Odbas.Prufer p → Odbas.Prufer p → Prop) :=
  fun p _ => Relations.Ne.cotransitive

theorem quasi_transitive :
    ∀ (p : ℕ) [Fact p.Prime], Endorelation.QuasiTransitive ((· ≠ ·) : Odbas.Prufer p → Odbas.Prufer p → Prop) :=
  fun p _ => Relations.Ne.quasi_transitive

theorem transitivity_of_incomparability :
    ∀ (p : ℕ) [Fact p.Prime], Endorelation.TransitivityOfIncomparability ((· ≠ ·) : Odbas.Prufer p → Odbas.Prufer p → Prop) :=
  fun p _ => Relations.Ne.transitivity_of_incomparability

theorem well_founded :
    ∀ (p : ℕ) [Fact p.Prime], ¬ Endorelation.WellFounded ((· ≠ ·) : Odbas.Prufer p → Odbas.Prufer p → Prop) :=
  fun p _ => Relations.Ne.not_well_founded

theorem left_total :
    ∀ (p : ℕ) [Fact p.Prime], Endorelation.LeftTotal ((· ≠ ·) : Odbas.Prufer p → Odbas.Prufer p → Prop) :=
  fun p _ => Relations.Ne.left_total

theorem right_total :
    ∀ (p : ℕ) [Fact p.Prime], Endorelation.RightTotal ((· ≠ ·) : Odbas.Prufer p → Odbas.Prufer p → Prop) :=
  fun p _ => Relations.Ne.right_total

theorem left_unique :
    ∀ (p : ℕ) [Fact p.Prime], ¬ Endorelation.LeftUnique ((· ≠ ·) : Odbas.Prufer p → Odbas.Prufer p → Prop) :=
  fun p _ => Relations.Ne.not_left_unique

theorem right_unique :
    ∀ (p : ℕ) [Fact p.Prime], ¬ Endorelation.RightUnique ((· ≠ ·) : Odbas.Prufer p → Odbas.Prufer p → Prop) :=
  fun p _ => Relations.Ne.not_right_unique

theorem left_euclidean :
    ∀ (p : ℕ) [Fact p.Prime], ¬ Endorelation.LeftEuclidean ((· ≠ ·) : Odbas.Prufer p → Odbas.Prufer p → Prop) :=
  fun p _ => Relations.Ne.not_left_euclidean

theorem right_euclidean :
    ∀ (p : ℕ) [Fact p.Prime], ¬ Endorelation.RightEuclidean ((· ≠ ·) : Odbas.Prufer p → Odbas.Prufer p → Prop) :=
  fun p _ => Relations.Ne.not_right_euclidean

theorem downward_directed :
    ∀ (p : ℕ) [Fact p.Prime], Endorelation.DownwardDirected ((· ≠ ·) : Odbas.Prufer p → Odbas.Prufer p → Prop) :=
  fun p _ => Relations.Ne.downward_directed

theorem upward_directed :
    ∀ (p : ℕ) [Fact p.Prime], Endorelation.UpwardDirected ((· ≠ ·) : Odbas.Prufer p → Odbas.Prufer p → Prop) :=
  fun p _ => Relations.Ne.upward_directed

theorem difunctional :
    ∀ (p : ℕ) [Fact p.Prime], ¬ Endorelation.Difunctional ((· ≠ ·) : Odbas.Prufer p → Odbas.Prufer p → Prop) :=
  fun p _ => Relations.Ne.not_difunctional

theorem dense :
    ∀ (p : ℕ) [Fact p.Prime], Endorelation.Dense ((· ≠ ·) : Odbas.Prufer p → Odbas.Prufer p → Prop) :=
  fun p _ => Relations.Ne.dense

theorem complete :
    ∀ (p : ℕ) [Fact p.Prime], Endorelation.Complete ((· ≠ ·) : Odbas.Prufer p → Odbas.Prufer p → Prop) :=
  fun p _ => Relations.Ne.complete

theorem comparable :
    ∀ (p : ℕ) [Fact p.Prime], ¬ Endorelation.Comparable ((· ≠ ·) : Odbas.Prufer p → Odbas.Prufer p → Prop) :=
  fun p _ => Relations.Ne.not_comparable

theorem incomparable :
    ∀ (p : ℕ) [Fact p.Prime], ¬ Endorelation.Incomparable ((· ≠ ·) : Odbas.Prufer p → Odbas.Prufer p → Prop) :=
  fun p _ => Relations.Ne.not_incomparable

theorem trichotomous :
    ∀ (p : ℕ) [Fact p.Prime], ¬ Endorelation.Trichotomous ((· ≠ ·) : Odbas.Prufer p → Odbas.Prufer p → Prop) :=
  fun p _ => Relations.Ne.not_trichotomous

theorem ferrers :
    ∀ (p : ℕ) [Fact p.Prime], ¬ Endorelation.Ferrers ((· ≠ ·) : Odbas.Prufer p → Odbas.Prufer p → Prop) :=
  fun p _ => Relations.Ne.not_ferrers

theorem semitransitive :
    ∀ (p : ℕ) [Fact p.Prime], ¬ Endorelation.Semitransitive ((· ≠ ·) : Odbas.Prufer p → Odbas.Prufer p → Prop) :=
  fun p _ => Relations.Ne.not_semitransitive

theorem has_increasing_pair :
    ∀ (p : ℕ) [Fact p.Prime], ¬ Endorelation.HasIncreasingPair ((· ≠ ·) : Odbas.Prufer p → Odbas.Prufer p → Prop) :=
  fun p _ => Relations.Ne.not_has_increasing_pair

theorem has_least :
    ∀ (p : ℕ) [Fact p.Prime], ¬ Endorelation.HasLeast ((· ≠ ·) : Odbas.Prufer p → Odbas.Prufer p → Prop) :=
  fun p _ => Relations.Ne.not_has_least

theorem has_greatest :
    ∀ (p : ℕ) [Fact p.Prime], ¬ Endorelation.HasGreatest ((· ≠ ·) : Odbas.Prufer p → Odbas.Prufer p → Prop) :=
  fun p _ => Relations.Ne.not_has_greatest

theorem subsets_have_least :
    ∀ (p : ℕ) [Fact p.Prime], ¬ Endorelation.SubsetsHaveLeast ((· ≠ ·) : Odbas.Prufer p → Odbas.Prufer p → Prop) :=
  fun p _ => Relations.Ne.not_subsets_have_least

theorem set_like :
    ∀ (p : ℕ) [Fact p.Prime], Endorelation.SetLike ((· ≠ ·) : Odbas.Prufer p → Odbas.Prufer p → Prop) :=
  fun p _ => Endorelation.setLike _

theorem many_to_many :
    ∀ (p : ℕ) [Fact p.Prime], Endorelation.ManyToMany ((· ≠ ·) : Odbas.Prufer p → Odbas.Prufer p → Prop) :=
  fun p _ => Relations.Ne.many_to_many

theorem locally_finite :
    ∀ (p : ℕ) [Fact p.Prime], ¬ Endorelation.LocallyFinite ((· ≠ ·) : Odbas.Prufer p → Odbas.Prufer p → Prop) :=
  fun p _ => Between.ne

end endorelation.prufer.ne
