import Mathlib.Data.Int.Notation
import Mathlib.Data.Nat.Notation
import Mathlib.Tactic.NormNum
import Odbas.Relations
import Odbas.Sizes

/-! (ℕ*, =) -/

namespace endorelation.nat_nonzero.eq
open Odbas

theorem universal :
    ¬ Endorelation.Universal ((· = ·) : {x : ℕ // x ≠ 0} → {x : ℕ // x ≠ 0} → Prop) :=
  Relations.Eq.not_universal

theorem empty : ¬ Endorelation.Empty ((· = ·) : {x : ℕ // x ≠ 0} → {x : ℕ // x ≠ 0} → Prop) :=
  Relations.Eq.not_empty

theorem identity : Endorelation.Identity ((· = ·) : {x : ℕ // x ≠ 0} → {x : ℕ // x ≠ 0} → Prop) :=
  Relations.Eq.identity

theorem anti_identity :
    ¬ Endorelation.AntiIdentity ((· = ·) : {x : ℕ // x ≠ 0} → {x : ℕ // x ≠ 0} → Prop) :=
  Relations.Eq.not_anti_identity

theorem reflexive :
    Endorelation.Reflexive ((· = ·) : {x : ℕ // x ≠ 0} → {x : ℕ // x ≠ 0} → Prop) :=
  Relations.Eq.reflexive

theorem anti_reflexive :
    ¬ Endorelation.AntiReflexive ((· = ·) : {x : ℕ // x ≠ 0} → {x : ℕ // x ≠ 0} → Prop) :=
  Relations.Eq.not_anti_reflexive

theorem coreflexive :
    Endorelation.Coreflexive ((· = ·) : {x : ℕ // x ≠ 0} → {x : ℕ // x ≠ 0} → Prop) :=
  Relations.Eq.coreflexive

theorem anti_coreflexive :
    ¬ Endorelation.AntiCoreflexive ((· = ·) : {x : ℕ // x ≠ 0} → {x : ℕ // x ≠ 0} → Prop) :=
  Relations.Eq.not_anti_coreflexive

theorem left_quasi_reflexive :
    Endorelation.LeftQuasiReflexive ((· = ·) : {x : ℕ // x ≠ 0} → {x : ℕ // x ≠ 0} → Prop) :=
  Relations.Eq.left_quasi_reflexive

theorem right_quasi_reflexive :
    Endorelation.RightQuasiReflexive ((· = ·) : {x : ℕ // x ≠ 0} → {x : ℕ // x ≠ 0} → Prop) :=
  Relations.Eq.right_quasi_reflexive

theorem symmetric :
    Endorelation.Symmetric ((· = ·) : {x : ℕ // x ≠ 0} → {x : ℕ // x ≠ 0} → Prop) :=
  Relations.Eq.symmetric

theorem asymmetric :
    ¬ Endorelation.Asymmetric ((· = ·) : {x : ℕ // x ≠ 0} → {x : ℕ // x ≠ 0} → Prop) :=
  Relations.Eq.not_asymmetric

theorem anti_symmetric :
    Endorelation.AntiSymmetric ((· = ·) : {x : ℕ // x ≠ 0} → {x : ℕ // x ≠ 0} → Prop) :=
  Relations.Eq.anti_symmetric

theorem anti_asymmetric :
    ¬ Endorelation.AntiAsymmetric ((· = ·) : {x : ℕ // x ≠ 0} → {x : ℕ // x ≠ 0} → Prop) :=
  Relations.Eq.not_anti_asymmetric

theorem transitive :
    Endorelation.Transitive ((· = ·) : {x : ℕ // x ≠ 0} → {x : ℕ // x ≠ 0} → Prop) :=
  Relations.Eq.transitive

theorem anti_transitive :
    ¬ Endorelation.AntiTransitive ((· = ·) : {x : ℕ // x ≠ 0} → {x : ℕ // x ≠ 0} → Prop) :=
  Relations.Eq.not_anti_transitive

theorem cotransitive :
    ¬ Endorelation.Cotransitive ((· = ·) : {x : ℕ // x ≠ 0} → {x : ℕ // x ≠ 0} → Prop) :=
  Relations.Eq.not_cotransitive

theorem quasi_transitive :
    Endorelation.QuasiTransitive ((· = ·) : {x : ℕ // x ≠ 0} → {x : ℕ // x ≠ 0} → Prop) :=
  Relations.Eq.quasi_transitive

theorem transitivity_of_incomparability :
    ¬ Endorelation.TransitivityOfIncomparability ((· = ·) : {x : ℕ // x ≠ 0} → {x : ℕ // x ≠ 0} → Prop) :=
  Relations.Eq.not_transitivity_of_incomparability

theorem well_founded :
    ¬ Endorelation.WellFounded ((· = ·) : {x : ℕ // x ≠ 0} → {x : ℕ // x ≠ 0} → Prop) :=
  Relations.Eq.not_well_founded

theorem left_total :
    Endorelation.LeftTotal ((· = ·) : {x : ℕ // x ≠ 0} → {x : ℕ // x ≠ 0} → Prop) :=
  Relations.Eq.left_total

theorem right_total :
    Endorelation.RightTotal ((· = ·) : {x : ℕ // x ≠ 0} → {x : ℕ // x ≠ 0} → Prop) :=
  Relations.Eq.right_total

theorem left_unique :
    Endorelation.LeftUnique ((· = ·) : {x : ℕ // x ≠ 0} → {x : ℕ // x ≠ 0} → Prop) :=
  Relations.Eq.left_unique

theorem right_unique :
    Endorelation.RightUnique ((· = ·) : {x : ℕ // x ≠ 0} → {x : ℕ // x ≠ 0} → Prop) :=
  Relations.Eq.right_unique

theorem left_euclidean :
    Endorelation.LeftEuclidean ((· = ·) : {x : ℕ // x ≠ 0} → {x : ℕ // x ≠ 0} → Prop) :=
  Relations.Eq.left_euclidean

theorem right_euclidean :
    Endorelation.RightEuclidean ((· = ·) : {x : ℕ // x ≠ 0} → {x : ℕ // x ≠ 0} → Prop) :=
  Relations.Eq.right_euclidean

theorem downward_directed :
    ¬ Endorelation.DownwardDirected ((· = ·) : {x : ℕ // x ≠ 0} → {x : ℕ // x ≠ 0} → Prop) :=
  Relations.Eq.not_downward_directed

theorem upward_directed :
    ¬ Endorelation.UpwardDirected ((· = ·) : {x : ℕ // x ≠ 0} → {x : ℕ // x ≠ 0} → Prop) :=
  Relations.Eq.not_upward_directed

theorem difunctional :
    Endorelation.Difunctional ((· = ·) : {x : ℕ // x ≠ 0} → {x : ℕ // x ≠ 0} → Prop) :=
  Relations.Eq.difunctional

theorem dense : Endorelation.Dense ((· = ·) : {x : ℕ // x ≠ 0} → {x : ℕ // x ≠ 0} → Prop) :=
  Relations.Eq.dense

theorem complete :
    ¬ Endorelation.Complete ((· = ·) : {x : ℕ // x ≠ 0} → {x : ℕ // x ≠ 0} → Prop) :=
  Relations.Eq.not_complete

theorem comparable :
    ¬ Endorelation.Comparable ((· = ·) : {x : ℕ // x ≠ 0} → {x : ℕ // x ≠ 0} → Prop) :=
  Relations.Eq.not_comparable

theorem incomparable :
    ¬ Endorelation.Incomparable ((· = ·) : {x : ℕ // x ≠ 0} → {x : ℕ // x ≠ 0} → Prop) :=
  Relations.Eq.not_incomparable

theorem trichotomous :
    ¬ Endorelation.Trichotomous ((· = ·) : {x : ℕ // x ≠ 0} → {x : ℕ // x ≠ 0} → Prop) :=
  Relations.Eq.not_trichotomous

theorem ferrers : ¬ Endorelation.Ferrers ((· = ·) : {x : ℕ // x ≠ 0} → {x : ℕ // x ≠ 0} → Prop) :=
  Relations.Eq.not_ferrers

theorem semitransitive :
    ¬ Endorelation.Semitransitive ((· = ·) : {x : ℕ // x ≠ 0} → {x : ℕ // x ≠ 0} → Prop) :=
  Relations.Eq.not_semitransitive

theorem has_increasing_pair :
    ¬ Endorelation.HasIncreasingPair ((· = ·) : {x : ℕ // x ≠ 0} → {x : ℕ // x ≠ 0} → Prop) :=
  Relations.Eq.not_has_increasing_pair

theorem has_least :
    ¬ Endorelation.HasLeast ((· = ·) : {x : ℕ // x ≠ 0} → {x : ℕ // x ≠ 0} → Prop) :=
  Relations.Eq.not_has_least

theorem has_greatest :
    ¬ Endorelation.HasGreatest ((· = ·) : {x : ℕ // x ≠ 0} → {x : ℕ // x ≠ 0} → Prop) :=
  Relations.Eq.not_has_greatest

theorem subsets_have_least :
    ¬ Endorelation.SubsetsHaveLeast ((· = ·) : {x : ℕ // x ≠ 0} → {x : ℕ // x ≠ 0} → Prop) :=
  Relations.Eq.not_subsets_have_least

theorem set_like : Endorelation.SetLike ((· = ·) : {x : ℕ // x ≠ 0} → {x : ℕ // x ≠ 0} → Prop) :=
  Endorelation.setLike _

end endorelation.nat_nonzero.eq
