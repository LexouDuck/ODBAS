import Mathlib.NumberTheory.Padics.PadicIntegers
import Odbas.Between
import Odbas.Relations
import Odbas.Sizes

/-! (ℤₚ, ≠) -/

namespace endorelation.padic_int.ne
open Odbas

theorem universal :
    ∀ (p : ℕ) [Fact p.Prime], ¬ Endorelation.Universal ((· ≠ ·) : PadicInt p → PadicInt p → Prop) :=
  fun p _ => Relations.Ne.not_universal

theorem empty :
    ∀ (p : ℕ) [Fact p.Prime], ¬ Endorelation.Empty ((· ≠ ·) : PadicInt p → PadicInt p → Prop) :=
  fun p _ => Relations.Ne.not_empty

theorem identity :
    ∀ (p : ℕ) [Fact p.Prime], ¬ Endorelation.Identity ((· ≠ ·) : PadicInt p → PadicInt p → Prop) :=
  fun p _ => Relations.Ne.not_identity

theorem anti_identity :
    ∀ (p : ℕ) [Fact p.Prime], Endorelation.AntiIdentity ((· ≠ ·) : PadicInt p → PadicInt p → Prop) :=
  fun p _ => Relations.Ne.anti_identity

theorem reflexive :
    ∀ (p : ℕ) [Fact p.Prime], ¬ Endorelation.Reflexive ((· ≠ ·) : PadicInt p → PadicInt p → Prop) :=
  fun p _ => Relations.Ne.not_reflexive

theorem anti_reflexive :
    ∀ (p : ℕ) [Fact p.Prime], Endorelation.AntiReflexive ((· ≠ ·) : PadicInt p → PadicInt p → Prop) :=
  fun p _ => Relations.Ne.anti_reflexive

theorem coreflexive :
    ∀ (p : ℕ) [Fact p.Prime], ¬ Endorelation.Coreflexive ((· ≠ ·) : PadicInt p → PadicInt p → Prop) :=
  fun p _ => Relations.Ne.not_coreflexive

theorem anti_coreflexive :
    ∀ (p : ℕ) [Fact p.Prime], Endorelation.AntiCoreflexive ((· ≠ ·) : PadicInt p → PadicInt p → Prop) :=
  fun p _ => Relations.Ne.anti_coreflexive

theorem left_quasi_reflexive :
    ∀ (p : ℕ) [Fact p.Prime], ¬ Endorelation.LeftQuasiReflexive ((· ≠ ·) : PadicInt p → PadicInt p → Prop) :=
  fun p _ => Relations.Ne.not_left_quasi_reflexive

theorem right_quasi_reflexive :
    ∀ (p : ℕ) [Fact p.Prime], ¬ Endorelation.RightQuasiReflexive ((· ≠ ·) : PadicInt p → PadicInt p → Prop) :=
  fun p _ => Relations.Ne.not_right_quasi_reflexive

theorem symmetric :
    ∀ (p : ℕ) [Fact p.Prime], Endorelation.Symmetric ((· ≠ ·) : PadicInt p → PadicInt p → Prop) :=
  fun p _ => Relations.Ne.symmetric

theorem asymmetric :
    ∀ (p : ℕ) [Fact p.Prime], ¬ Endorelation.Asymmetric ((· ≠ ·) : PadicInt p → PadicInt p → Prop) :=
  fun p _ => Relations.Ne.not_asymmetric

theorem anti_symmetric :
    ∀ (p : ℕ) [Fact p.Prime], ¬ Endorelation.AntiSymmetric ((· ≠ ·) : PadicInt p → PadicInt p → Prop) :=
  fun p _ => Relations.Ne.not_anti_symmetric

theorem anti_asymmetric :
    ∀ (p : ℕ) [Fact p.Prime], Endorelation.AntiAsymmetric ((· ≠ ·) : PadicInt p → PadicInt p → Prop) :=
  fun p _ => Relations.Ne.anti_asymmetric

theorem transitive :
    ∀ (p : ℕ) [Fact p.Prime], ¬ Endorelation.Transitive ((· ≠ ·) : PadicInt p → PadicInt p → Prop) :=
  fun p _ => Relations.Ne.not_transitive

theorem anti_transitive :
    ∀ (p : ℕ) [Fact p.Prime], ¬ Endorelation.AntiTransitive ((· ≠ ·) : PadicInt p → PadicInt p → Prop) :=
  fun p _ => Relations.Ne.not_anti_transitive

theorem cotransitive :
    ∀ (p : ℕ) [Fact p.Prime], Endorelation.Cotransitive ((· ≠ ·) : PadicInt p → PadicInt p → Prop) :=
  fun p _ => Relations.Ne.cotransitive

theorem quasi_transitive :
    ∀ (p : ℕ) [Fact p.Prime], Endorelation.QuasiTransitive ((· ≠ ·) : PadicInt p → PadicInt p → Prop) :=
  fun p _ => Relations.Ne.quasi_transitive

theorem transitivity_of_incomparability :
    ∀ (p : ℕ) [Fact p.Prime], Endorelation.TransitivityOfIncomparability ((· ≠ ·) : PadicInt p → PadicInt p → Prop) :=
  fun p _ => Relations.Ne.transitivity_of_incomparability

theorem well_founded :
    ∀ (p : ℕ) [Fact p.Prime], ¬ Endorelation.WellFounded ((· ≠ ·) : PadicInt p → PadicInt p → Prop) :=
  fun p _ => Relations.Ne.not_well_founded

theorem left_total :
    ∀ (p : ℕ) [Fact p.Prime], Endorelation.LeftTotal ((· ≠ ·) : PadicInt p → PadicInt p → Prop) :=
  fun p _ => Relations.Ne.left_total

theorem right_total :
    ∀ (p : ℕ) [Fact p.Prime], Endorelation.RightTotal ((· ≠ ·) : PadicInt p → PadicInt p → Prop) :=
  fun p _ => Relations.Ne.right_total

theorem left_unique :
    ∀ (p : ℕ) [Fact p.Prime], ¬ Endorelation.LeftUnique ((· ≠ ·) : PadicInt p → PadicInt p → Prop) :=
  fun p _ => Relations.Ne.not_left_unique

theorem right_unique :
    ∀ (p : ℕ) [Fact p.Prime], ¬ Endorelation.RightUnique ((· ≠ ·) : PadicInt p → PadicInt p → Prop) :=
  fun p _ => Relations.Ne.not_right_unique

theorem left_euclidean :
    ∀ (p : ℕ) [Fact p.Prime], ¬ Endorelation.LeftEuclidean ((· ≠ ·) : PadicInt p → PadicInt p → Prop) :=
  fun p _ => Relations.Ne.not_left_euclidean

theorem right_euclidean :
    ∀ (p : ℕ) [Fact p.Prime], ¬ Endorelation.RightEuclidean ((· ≠ ·) : PadicInt p → PadicInt p → Prop) :=
  fun p _ => Relations.Ne.not_right_euclidean

theorem downward_directed :
    ∀ (p : ℕ) [Fact p.Prime], Endorelation.DownwardDirected ((· ≠ ·) : PadicInt p → PadicInt p → Prop) :=
  fun p _ => Relations.Ne.downward_directed

theorem upward_directed :
    ∀ (p : ℕ) [Fact p.Prime], Endorelation.UpwardDirected ((· ≠ ·) : PadicInt p → PadicInt p → Prop) :=
  fun p _ => Relations.Ne.upward_directed

theorem difunctional :
    ∀ (p : ℕ) [Fact p.Prime], ¬ Endorelation.Difunctional ((· ≠ ·) : PadicInt p → PadicInt p → Prop) :=
  fun p _ => Relations.Ne.not_difunctional

theorem dense :
    ∀ (p : ℕ) [Fact p.Prime], Endorelation.Dense ((· ≠ ·) : PadicInt p → PadicInt p → Prop) :=
  fun p _ => Relations.Ne.dense

theorem complete :
    ∀ (p : ℕ) [Fact p.Prime], Endorelation.Complete ((· ≠ ·) : PadicInt p → PadicInt p → Prop) :=
  fun p _ => Relations.Ne.complete

theorem comparable :
    ∀ (p : ℕ) [Fact p.Prime], ¬ Endorelation.Comparable ((· ≠ ·) : PadicInt p → PadicInt p → Prop) :=
  fun p _ => Relations.Ne.not_comparable

theorem incomparable :
    ∀ (p : ℕ) [Fact p.Prime], ¬ Endorelation.Incomparable ((· ≠ ·) : PadicInt p → PadicInt p → Prop) :=
  fun p _ => Relations.Ne.not_incomparable

theorem trichotomous :
    ∀ (p : ℕ) [Fact p.Prime], ¬ Endorelation.Trichotomous ((· ≠ ·) : PadicInt p → PadicInt p → Prop) :=
  fun p _ => Relations.Ne.not_trichotomous

theorem ferrers :
    ∀ (p : ℕ) [Fact p.Prime], ¬ Endorelation.Ferrers ((· ≠ ·) : PadicInt p → PadicInt p → Prop) :=
  fun p _ => Relations.Ne.not_ferrers

theorem semitransitive :
    ∀ (p : ℕ) [Fact p.Prime], ¬ Endorelation.Semitransitive ((· ≠ ·) : PadicInt p → PadicInt p → Prop) :=
  fun p _ => Relations.Ne.not_semitransitive

theorem has_increasing_pair :
    ∀ (p : ℕ) [Fact p.Prime], ¬ Endorelation.HasIncreasingPair ((· ≠ ·) : PadicInt p → PadicInt p → Prop) :=
  fun p _ => Relations.Ne.not_has_increasing_pair

theorem has_least :
    ∀ (p : ℕ) [Fact p.Prime], ¬ Endorelation.HasLeast ((· ≠ ·) : PadicInt p → PadicInt p → Prop) :=
  fun p _ => Relations.Ne.not_has_least

theorem has_greatest :
    ∀ (p : ℕ) [Fact p.Prime], ¬ Endorelation.HasGreatest ((· ≠ ·) : PadicInt p → PadicInt p → Prop) :=
  fun p _ => Relations.Ne.not_has_greatest

theorem subsets_have_least :
    ∀ (p : ℕ) [Fact p.Prime], ¬ Endorelation.SubsetsHaveLeast ((· ≠ ·) : PadicInt p → PadicInt p → Prop) :=
  fun p _ => Relations.Ne.not_subsets_have_least

theorem set_like :
    ∀ (p : ℕ) [Fact p.Prime], Endorelation.SetLike ((· ≠ ·) : PadicInt p → PadicInt p → Prop) :=
  fun p _ => Endorelation.setLike _

theorem many_to_many :
    ∀ (p : ℕ) [Fact p.Prime], Endorelation.ManyToMany ((· ≠ ·) : PadicInt p → PadicInt p → Prop) :=
  fun p _ => Relations.Ne.many_to_many

theorem locally_finite :
    ∀ (p : ℕ) [Fact p.Prime], ¬ Endorelation.LocallyFinite ((· ≠ ·) : PadicInt p → PadicInt p → Prop) :=
  fun p _ => Between.ne

end endorelation.padic_int.ne
