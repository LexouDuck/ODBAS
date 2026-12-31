import Mathlib.Algebra.CharZero.Infinite
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.Ring.Rat
import Odbas.Relations

/-! (ℚ, >) -/

namespace endorelation.rat.gt
open Odbas

private theorem o' : Relations.Line (· < · : ℚ → ℚ → Prop) := Relations.line ℚ
private theorem o : Relations.Line (fun a b : ℚ => b < a) := o'.flip

theorem universal : ¬ Endorelation.Universal ((· > ·) : ℚ → ℚ → Prop) :=
  Relations.Open.not_universal o.toOpen

theorem empty : ¬ Endorelation.Empty ((· > ·) : ℚ → ℚ → Prop) := Relations.Open.not_empty o.toOpen

theorem identity : ¬ Endorelation.Identity ((· > ·) : ℚ → ℚ → Prop) :=
  Relations.Open.not_identity o.toOpen

theorem anti_identity : ¬ Endorelation.AntiIdentity ((· > ·) : ℚ → ℚ → Prop) :=
  Relations.Open.not_anti_identity o.toOpen

theorem reflexive : ¬ Endorelation.Reflexive ((· > ·) : ℚ → ℚ → Prop) :=
  Relations.Open.not_reflexive o.toOpen

theorem anti_reflexive : Endorelation.AntiReflexive ((· > ·) : ℚ → ℚ → Prop) :=
  Relations.Open.anti_reflexive o.toOpen

theorem coreflexive : ¬ Endorelation.Coreflexive ((· > ·) : ℚ → ℚ → Prop) :=
  Relations.Open.not_coreflexive o.toOpen

theorem anti_coreflexive : Endorelation.AntiCoreflexive ((· > ·) : ℚ → ℚ → Prop) :=
  Relations.Open.anti_coreflexive o.toOpen

theorem left_quasi_reflexive : ¬ Endorelation.LeftQuasiReflexive ((· > ·) : ℚ → ℚ → Prop) :=
  Relations.Open.not_left_quasi_reflexive o.toOpen

theorem right_quasi_reflexive : ¬ Endorelation.RightQuasiReflexive ((· > ·) : ℚ → ℚ → Prop) :=
  Relations.Open.not_right_quasi_reflexive o.toOpen

theorem symmetric : ¬ Endorelation.Symmetric ((· > ·) : ℚ → ℚ → Prop) :=
  Relations.Open.not_symmetric o.toOpen

theorem asymmetric : Endorelation.Asymmetric ((· > ·) : ℚ → ℚ → Prop) :=
  Relations.Open.asymmetric o.toOpen

theorem anti_symmetric : Endorelation.AntiSymmetric ((· > ·) : ℚ → ℚ → Prop) :=
  Relations.Open.anti_symmetric o.toOpen

theorem anti_asymmetric : Endorelation.AntiAsymmetric ((· > ·) : ℚ → ℚ → Prop) :=
  Relations.Open.anti_asymmetric o.toOpen

theorem transitive : Endorelation.Transitive ((· > ·) : ℚ → ℚ → Prop) :=
  Relations.Open.transitive o.toOpen

theorem anti_transitive : ¬ Endorelation.AntiTransitive ((· > ·) : ℚ → ℚ → Prop) :=
  Relations.Open.not_anti_transitive o.toOpen

theorem quasi_transitive : Endorelation.QuasiTransitive ((· > ·) : ℚ → ℚ → Prop) :=
  Relations.Open.quasi_transitive o.toOpen

theorem well_founded : ¬ Endorelation.WellFounded ((· > ·) : ℚ → ℚ → Prop) :=
  Relations.Open.not_well_founded o.toOpen

theorem left_total : Endorelation.LeftTotal ((· > ·) : ℚ → ℚ → Prop) :=
  Relations.Open.left_total o.toOpen

theorem right_total : Endorelation.RightTotal ((· > ·) : ℚ → ℚ → Prop) :=
  Relations.Open.right_total o.toOpen

theorem left_unique : ¬ Endorelation.LeftUnique ((· > ·) : ℚ → ℚ → Prop) :=
  Relations.Open.not_left_unique o.toOpen

theorem right_unique : ¬ Endorelation.RightUnique ((· > ·) : ℚ → ℚ → Prop) :=
  Relations.Open.not_right_unique o.toOpen

theorem left_euclidean : ¬ Endorelation.LeftEuclidean ((· > ·) : ℚ → ℚ → Prop) :=
  Relations.Open.not_left_euclidean o.toOpen

theorem right_euclidean : ¬ Endorelation.RightEuclidean ((· > ·) : ℚ → ℚ → Prop) :=
  Relations.Open.not_right_euclidean o.toOpen

theorem difunctional : ¬ Endorelation.Difunctional ((· > ·) : ℚ → ℚ → Prop) :=
  Relations.Open.not_difunctional o.toOpen

theorem dense : Endorelation.Dense ((· > ·) : ℚ → ℚ → Prop) := Relations.Open.dense o.toOpen

theorem comparable : ¬ Endorelation.Comparable ((· > ·) : ℚ → ℚ → Prop) :=
  Relations.Open.not_comparable o.toOpen

theorem incomparable : ¬ Endorelation.Incomparable ((· > ·) : ℚ → ℚ → Prop) :=
  Relations.Open.not_incomparable o.toOpen

theorem has_increasing_pair : ¬ Endorelation.HasIncreasingPair ((· > ·) : ℚ → ℚ → Prop) :=
  Relations.Open.not_has_increasing_pair o.toOpen

theorem has_least : ¬ Endorelation.HasLeast ((· > ·) : ℚ → ℚ → Prop) :=
  Relations.Open.not_has_least o.toOpen

theorem has_greatest : ¬ Endorelation.HasGreatest ((· > ·) : ℚ → ℚ → Prop) :=
  Relations.Open.not_has_greatest o.toOpen

theorem subsets_have_least : ¬ Endorelation.SubsetsHaveLeast ((· > ·) : ℚ → ℚ → Prop) :=
  Relations.Open.not_subsets_have_least o.toOpen

theorem cotransitive : Endorelation.Cotransitive ((· > ·) : ℚ → ℚ → Prop) :=
  Relations.Line.cotransitive o

theorem complete : Endorelation.Complete ((· > ·) : ℚ → ℚ → Prop) := Relations.Line.complete o

theorem transitivity_of_incomparability :
    Endorelation.TransitivityOfIncomparability ((· > ·) : ℚ → ℚ → Prop) :=
  Relations.Line.transitivity_of_incomparability o

theorem trichotomous : Endorelation.Trichotomous ((· > ·) : ℚ → ℚ → Prop) :=
  Relations.Line.trichotomous o

theorem ferrers : Endorelation.Ferrers ((· > ·) : ℚ → ℚ → Prop) := Relations.Line.ferrers o

theorem semitransitive : Endorelation.Semitransitive ((· > ·) : ℚ → ℚ → Prop) :=
  Relations.Line.semitransitive o

theorem upward_directed : Endorelation.UpwardDirected ((· > ·) : ℚ → ℚ → Prop) :=
  Relations.Line.upward_directed o

theorem downward_directed : Endorelation.DownwardDirected ((· > ·) : ℚ → ℚ → Prop) :=
  Relations.Line.downward_directed o

theorem set_like : Endorelation.SetLike ((· > ·) : ℚ → ℚ → Prop) := Endorelation.setLike _

end endorelation.rat.gt
