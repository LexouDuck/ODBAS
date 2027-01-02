import Odbas
import Odbas.Between
import Odbas.BitFacts
import Odbas.Bits
import Odbas.Complete
import Odbas.Moves
import Odbas.RelationMoves
import Odbas.Relations

/-! (𝔹ⁿ, =) -/

namespace endorelation.bits.eq
open Odbas

theorem universal :
    ∀ (n : ℕ) [NeZero n], ¬ Endorelation.Universal ((· = ·) : Odbas.Bits n → Odbas.Bits n → Prop) :=
  fun n _ => Relations.Eq.not_universal

theorem empty :
    ∀ (n : ℕ) [NeZero n], ¬ Endorelation.Empty ((· = ·) : Odbas.Bits n → Odbas.Bits n → Prop) :=
  fun n _ => Relations.Eq.not_empty

theorem identity :
    ∀ (n : ℕ) [NeZero n], Endorelation.Identity ((· = ·) : Odbas.Bits n → Odbas.Bits n → Prop) :=
  fun n _ => Relations.Eq.identity

theorem anti_identity :
    ∀ (n : ℕ) [NeZero n], ¬ Endorelation.AntiIdentity ((· = ·) : Odbas.Bits n → Odbas.Bits n → Prop) :=
  fun n _ => Relations.Eq.not_anti_identity

theorem reflexive :
    ∀ (n : ℕ) [NeZero n], Endorelation.Reflexive ((· = ·) : Odbas.Bits n → Odbas.Bits n → Prop) :=
  fun n _ => Relations.Eq.reflexive

theorem anti_reflexive :
    ∀ (n : ℕ) [NeZero n], ¬ Endorelation.AntiReflexive ((· = ·) : Odbas.Bits n → Odbas.Bits n → Prop) :=
  fun n _ => Relations.Eq.not_anti_reflexive

theorem coreflexive :
    ∀ (n : ℕ) [NeZero n], Endorelation.Coreflexive ((· = ·) : Odbas.Bits n → Odbas.Bits n → Prop) :=
  fun n _ => Relations.Eq.coreflexive

theorem anti_coreflexive :
    ∀ (n : ℕ) [NeZero n], ¬ Endorelation.AntiCoreflexive ((· = ·) : Odbas.Bits n → Odbas.Bits n → Prop) :=
  fun n _ => Relations.Eq.not_anti_coreflexive

theorem left_quasi_reflexive :
    ∀ (n : ℕ) [NeZero n], Endorelation.LeftQuasiReflexive ((· = ·) : Odbas.Bits n → Odbas.Bits n → Prop) :=
  fun n _ => Relations.Eq.left_quasi_reflexive

theorem right_quasi_reflexive :
    ∀ (n : ℕ) [NeZero n], Endorelation.RightQuasiReflexive ((· = ·) : Odbas.Bits n → Odbas.Bits n → Prop) :=
  fun n _ => Relations.Eq.right_quasi_reflexive

theorem symmetric :
    ∀ (n : ℕ) [NeZero n], Endorelation.Symmetric ((· = ·) : Odbas.Bits n → Odbas.Bits n → Prop) :=
  fun n _ => Relations.Eq.symmetric

theorem asymmetric :
    ∀ (n : ℕ) [NeZero n], ¬ Endorelation.Asymmetric ((· = ·) : Odbas.Bits n → Odbas.Bits n → Prop) :=
  fun n _ => Relations.Eq.not_asymmetric

theorem anti_symmetric :
    ∀ (n : ℕ) [NeZero n], Endorelation.AntiSymmetric ((· = ·) : Odbas.Bits n → Odbas.Bits n → Prop) :=
  fun n _ => Relations.Eq.anti_symmetric

theorem anti_asymmetric :
    ∀ (n : ℕ) [NeZero n], ¬ Endorelation.AntiAsymmetric ((· = ·) : Odbas.Bits n → Odbas.Bits n → Prop) :=
  fun n _ => Relations.Eq.not_anti_asymmetric

theorem transitive :
    ∀ (n : ℕ) [NeZero n], Endorelation.Transitive ((· = ·) : Odbas.Bits n → Odbas.Bits n → Prop) :=
  fun n _ => Relations.Eq.transitive

theorem anti_transitive :
    ∀ (n : ℕ) [NeZero n], ¬ Endorelation.AntiTransitive ((· = ·) : Odbas.Bits n → Odbas.Bits n → Prop) :=
  fun n _ => Relations.Eq.not_anti_transitive

theorem cotransitive :
    ∀ (n : ℕ) [NeZero n], ¬ Endorelation.Cotransitive ((· = ·) : Odbas.Bits n → Odbas.Bits n → Prop) :=
  fun n _ => Relations.Eq.not_cotransitive

theorem quasi_transitive :
    ∀ (n : ℕ) [NeZero n], Endorelation.QuasiTransitive ((· = ·) : Odbas.Bits n → Odbas.Bits n → Prop) :=
  fun n _ => Relations.Eq.quasi_transitive

theorem transitivity_of_incomparability :
    ∀ (n : ℕ) [NeZero n], ¬ Endorelation.TransitivityOfIncomparability ((· = ·) : Odbas.Bits n → Odbas.Bits n → Prop) :=
  fun n _ => Relations.Eq.not_transitivity_of_incomparability

theorem well_founded :
    ∀ (n : ℕ) [NeZero n], ¬ Endorelation.WellFounded ((· = ·) : Odbas.Bits n → Odbas.Bits n → Prop) :=
  fun n _ => Relations.Eq.not_well_founded

theorem left_total :
    ∀ (n : ℕ) [NeZero n], Endorelation.LeftTotal ((· = ·) : Odbas.Bits n → Odbas.Bits n → Prop) :=
  fun n _ => Relations.Eq.left_total

theorem right_total :
    ∀ (n : ℕ) [NeZero n], Endorelation.RightTotal ((· = ·) : Odbas.Bits n → Odbas.Bits n → Prop) :=
  fun n _ => Relations.Eq.right_total

theorem left_unique :
    ∀ (n : ℕ) [NeZero n], Endorelation.LeftUnique ((· = ·) : Odbas.Bits n → Odbas.Bits n → Prop) :=
  fun n _ => Relations.Eq.left_unique

theorem right_unique :
    ∀ (n : ℕ) [NeZero n], Endorelation.RightUnique ((· = ·) : Odbas.Bits n → Odbas.Bits n → Prop) :=
  fun n _ => Relations.Eq.right_unique

theorem left_euclidean :
    ∀ (n : ℕ) [NeZero n], Endorelation.LeftEuclidean ((· = ·) : Odbas.Bits n → Odbas.Bits n → Prop) :=
  fun n _ => Relations.Eq.left_euclidean

theorem right_euclidean :
    ∀ (n : ℕ) [NeZero n], Endorelation.RightEuclidean ((· = ·) : Odbas.Bits n → Odbas.Bits n → Prop) :=
  fun n _ => Relations.Eq.right_euclidean

theorem difunctional :
    ∀ (n : ℕ) [NeZero n], Endorelation.Difunctional ((· = ·) : Odbas.Bits n → Odbas.Bits n → Prop) :=
  fun n _ => Relations.Eq.difunctional

theorem downward_directed :
    ∀ (n : ℕ) [NeZero n], ¬ Endorelation.DownwardDirected ((· = ·) : Odbas.Bits n → Odbas.Bits n → Prop) :=
  fun n _ => Relations.Eq.not_downward_directed

theorem upward_directed :
    ∀ (n : ℕ) [NeZero n], ¬ Endorelation.UpwardDirected ((· = ·) : Odbas.Bits n → Odbas.Bits n → Prop) :=
  fun n _ => Relations.Eq.not_upward_directed

theorem dense :
    ∀ (n : ℕ) [NeZero n], Endorelation.Dense ((· = ·) : Odbas.Bits n → Odbas.Bits n → Prop) :=
  fun n _ => Relations.Eq.dense

theorem locally_finite :
    ∀ (n : ℕ) [NeZero n], Endorelation.LocallyFinite ((· = ·) : Odbas.Bits n → Odbas.Bits n → Prop) :=
  fun n _ => Between.finite

theorem complete :
    ∀ (n : ℕ) [NeZero n], ¬ Endorelation.Complete ((· = ·) : Odbas.Bits n → Odbas.Bits n → Prop) :=
  fun n _ => Relations.Eq.not_complete

theorem comparable :
    ∀ (n : ℕ) [NeZero n], ¬ Endorelation.Comparable ((· = ·) : Odbas.Bits n → Odbas.Bits n → Prop) :=
  fun n _ => Relations.Eq.not_comparable

theorem incomparable :
    ∀ (n : ℕ) [NeZero n], ¬ Endorelation.Incomparable ((· = ·) : Odbas.Bits n → Odbas.Bits n → Prop) :=
  fun n _ => Relations.Eq.not_incomparable

theorem trichotomous :
    ∀ (n : ℕ) [NeZero n], ¬ Endorelation.Trichotomous ((· = ·) : Odbas.Bits n → Odbas.Bits n → Prop) :=
  fun n _ => Relations.Eq.not_trichotomous

theorem set_like :
    ∀ (n : ℕ) [NeZero n], Endorelation.SetLike ((· = ·) : Odbas.Bits n → Odbas.Bits n → Prop) :=
  fun n _ => Endorelation.setLike _

theorem ferrers :
    ∀ (n : ℕ) [NeZero n], ¬ Endorelation.Ferrers ((· = ·) : Odbas.Bits n → Odbas.Bits n → Prop) :=
  fun n _ => Relations.Eq.not_ferrers

theorem semitransitive :
    ∀ (n : ℕ) [NeZero n], ¬ Endorelation.Semitransitive ((· = ·) : Odbas.Bits n → Odbas.Bits n → Prop) :=
  fun n _ => Relations.Eq.not_semitransitive

theorem has_increasing_pair :
    ∀ (n : ℕ) [NeZero n], Endorelation.HasIncreasingPair ((· = ·) : Odbas.Bits n → Odbas.Bits n → Prop) :=
  fun n _ => Relations.Eq.has_increasing_pair

theorem has_least :
    ∀ (n : ℕ) [NeZero n], ¬ Endorelation.HasLeast ((· = ·) : Odbas.Bits n → Odbas.Bits n → Prop) :=
  fun n _ => Relations.Eq.not_has_least

theorem has_greatest :
    ∀ (n : ℕ) [NeZero n], ¬ Endorelation.HasGreatest ((· = ·) : Odbas.Bits n → Odbas.Bits n → Prop) :=
  fun n _ => Relations.Eq.not_has_greatest

theorem has_joins :
    ¬ ∀ (n : ℕ) [NeZero n], Endorelation.HasJoins ((· = ·) : Odbas.Bits n → Odbas.Bits n → Prop) :=
  fun h => absurd (h 1) (by decide)

theorem has_meets :
    ¬ ∀ (n : ℕ) [NeZero n], Endorelation.HasMeets ((· = ·) : Odbas.Bits n → Odbas.Bits n → Prop) :=
  fun h => absurd (h 1) (by decide)

theorem subsets_have_least :
    ∀ (n : ℕ) [NeZero n], ¬ Endorelation.SubsetsHaveLeast ((· = ·) : Odbas.Bits n → Odbas.Bits n → Prop) :=
  fun n _ => Relations.Eq.not_subsets_have_least

end endorelation.bits.eq
