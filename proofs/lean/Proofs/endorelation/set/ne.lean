import Mathlib.SetTheory.ZFC.Basic
import Odbas.Between
import Odbas.Relations
import Odbas.Sets
import Odbas.Sizes

/-! (Set, ≠) -/

namespace endorelation.set.ne
open Odbas

theorem universal : ¬ Endorelation.Universal ((· ≠ ·) : ZFSet.{0} → ZFSet.{0} → Prop) :=
  Relations.Ne.not_universal

theorem empty : ¬ Endorelation.Empty ((· ≠ ·) : ZFSet.{0} → ZFSet.{0} → Prop) :=
  Relations.Ne.not_empty

theorem identity : ¬ Endorelation.Identity ((· ≠ ·) : ZFSet.{0} → ZFSet.{0} → Prop) :=
  Relations.Ne.not_identity

theorem anti_identity : Endorelation.AntiIdentity ((· ≠ ·) : ZFSet.{0} → ZFSet.{0} → Prop) :=
  Relations.Ne.anti_identity

theorem reflexive : ¬ Endorelation.Reflexive ((· ≠ ·) : ZFSet.{0} → ZFSet.{0} → Prop) :=
  Relations.Ne.not_reflexive

theorem anti_reflexive : Endorelation.AntiReflexive ((· ≠ ·) : ZFSet.{0} → ZFSet.{0} → Prop) :=
  Relations.Ne.anti_reflexive

theorem coreflexive : ¬ Endorelation.Coreflexive ((· ≠ ·) : ZFSet.{0} → ZFSet.{0} → Prop) :=
  Relations.Ne.not_coreflexive

theorem anti_coreflexive : Endorelation.AntiCoreflexive ((· ≠ ·) : ZFSet.{0} → ZFSet.{0} → Prop) :=
  Relations.Ne.anti_coreflexive

theorem left_quasi_reflexive :
    ¬ Endorelation.LeftQuasiReflexive ((· ≠ ·) : ZFSet.{0} → ZFSet.{0} → Prop) :=
  Relations.Ne.not_left_quasi_reflexive

theorem right_quasi_reflexive :
    ¬ Endorelation.RightQuasiReflexive ((· ≠ ·) : ZFSet.{0} → ZFSet.{0} → Prop) :=
  Relations.Ne.not_right_quasi_reflexive

theorem symmetric : Endorelation.Symmetric ((· ≠ ·) : ZFSet.{0} → ZFSet.{0} → Prop) :=
  Relations.Ne.symmetric

theorem asymmetric : ¬ Endorelation.Asymmetric ((· ≠ ·) : ZFSet.{0} → ZFSet.{0} → Prop) :=
  Relations.Ne.not_asymmetric

theorem anti_symmetric : ¬ Endorelation.AntiSymmetric ((· ≠ ·) : ZFSet.{0} → ZFSet.{0} → Prop) :=
  Relations.Ne.not_anti_symmetric

theorem anti_asymmetric : Endorelation.AntiAsymmetric ((· ≠ ·) : ZFSet.{0} → ZFSet.{0} → Prop) :=
  Relations.Ne.anti_asymmetric

theorem transitive : ¬ Endorelation.Transitive ((· ≠ ·) : ZFSet.{0} → ZFSet.{0} → Prop) :=
  Relations.Ne.not_transitive

theorem anti_transitive : ¬ Endorelation.AntiTransitive ((· ≠ ·) : ZFSet.{0} → ZFSet.{0} → Prop) :=
  Relations.Ne.not_anti_transitive

theorem cotransitive : Endorelation.Cotransitive ((· ≠ ·) : ZFSet.{0} → ZFSet.{0} → Prop) :=
  Relations.Ne.cotransitive

theorem quasi_transitive : Endorelation.QuasiTransitive ((· ≠ ·) : ZFSet.{0} → ZFSet.{0} → Prop) :=
  Relations.Ne.quasi_transitive

theorem transitivity_of_incomparability :
    Endorelation.TransitivityOfIncomparability ((· ≠ ·) : ZFSet.{0} → ZFSet.{0} → Prop) :=
  Relations.Ne.transitivity_of_incomparability

theorem well_founded : ¬ Endorelation.WellFounded ((· ≠ ·) : ZFSet.{0} → ZFSet.{0} → Prop) :=
  Relations.Ne.not_well_founded

theorem left_total : Endorelation.LeftTotal ((· ≠ ·) : ZFSet.{0} → ZFSet.{0} → Prop) :=
  Relations.Ne.left_total

theorem right_total : Endorelation.RightTotal ((· ≠ ·) : ZFSet.{0} → ZFSet.{0} → Prop) :=
  Relations.Ne.right_total

theorem left_unique : ¬ Endorelation.LeftUnique ((· ≠ ·) : ZFSet.{0} → ZFSet.{0} → Prop) :=
  Relations.Ne.not_left_unique

theorem right_unique : ¬ Endorelation.RightUnique ((· ≠ ·) : ZFSet.{0} → ZFSet.{0} → Prop) :=
  Relations.Ne.not_right_unique

theorem left_euclidean : ¬ Endorelation.LeftEuclidean ((· ≠ ·) : ZFSet.{0} → ZFSet.{0} → Prop) :=
  Relations.Ne.not_left_euclidean

theorem right_euclidean : ¬ Endorelation.RightEuclidean ((· ≠ ·) : ZFSet.{0} → ZFSet.{0} → Prop) :=
  Relations.Ne.not_right_euclidean

theorem downward_directed :
    Endorelation.DownwardDirected ((· ≠ ·) : ZFSet.{0} → ZFSet.{0} → Prop) :=
  Relations.Ne.downward_directed

theorem upward_directed : Endorelation.UpwardDirected ((· ≠ ·) : ZFSet.{0} → ZFSet.{0} → Prop) :=
  Relations.Ne.upward_directed

theorem difunctional : ¬ Endorelation.Difunctional ((· ≠ ·) : ZFSet.{0} → ZFSet.{0} → Prop) :=
  Relations.Ne.not_difunctional

theorem dense : Endorelation.Dense ((· ≠ ·) : ZFSet.{0} → ZFSet.{0} → Prop) := Relations.Ne.dense

theorem complete : Endorelation.Complete ((· ≠ ·) : ZFSet.{0} → ZFSet.{0} → Prop) :=
  Relations.Ne.complete

theorem comparable : ¬ Endorelation.Comparable ((· ≠ ·) : ZFSet.{0} → ZFSet.{0} → Prop) :=
  Relations.Ne.not_comparable

theorem incomparable : ¬ Endorelation.Incomparable ((· ≠ ·) : ZFSet.{0} → ZFSet.{0} → Prop) :=
  Relations.Ne.not_incomparable

theorem trichotomous : ¬ Endorelation.Trichotomous ((· ≠ ·) : ZFSet.{0} → ZFSet.{0} → Prop) :=
  Relations.Ne.not_trichotomous

theorem ferrers : ¬ Endorelation.Ferrers ((· ≠ ·) : ZFSet.{0} → ZFSet.{0} → Prop) :=
  Relations.Ne.not_ferrers

theorem semitransitive : ¬ Endorelation.Semitransitive ((· ≠ ·) : ZFSet.{0} → ZFSet.{0} → Prop) :=
  Relations.Ne.not_semitransitive

theorem has_increasing_pair :
    ¬ Endorelation.HasIncreasingPair ((· ≠ ·) : ZFSet.{0} → ZFSet.{0} → Prop) :=
  Relations.Ne.not_has_increasing_pair

theorem has_least : ¬ Endorelation.HasLeast ((· ≠ ·) : ZFSet.{0} → ZFSet.{0} → Prop) :=
  Relations.Ne.not_has_least

theorem has_greatest : ¬ Endorelation.HasGreatest ((· ≠ ·) : ZFSet.{0} → ZFSet.{0} → Prop) :=
  Relations.Ne.not_has_greatest

theorem subsets_have_least :
    ¬ Endorelation.SubsetsHaveLeast ((· ≠ ·) : ZFSet.{0} → ZFSet.{0} → Prop) :=
  Relations.Ne.not_subsets_have_least

theorem set_like : ¬ Endorelation.SetLike ((· ≠ ·) : ZFSet.{0} → ZFSet.{0} → Prop) :=
  Sets.too_many (a := ∅) (fun x => {x}) ZFSet.singleton_injective fun x h =>
    ZFSet.notMem_empty x (h ▸ ZFSet.mem_singleton.mpr rfl)

theorem locally_finite : ¬ Endorelation.LocallyFinite ((· ≠ ·) : ZFSet.{0} → ZFSet.{0} → Prop) :=
  Between.ne

end endorelation.set.ne
