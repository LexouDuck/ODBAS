import Mathlib.Algebra.CharZero.Infinite
import Mathlib.Algebra.Order.Field.Basic
import Odbas.Relations

/-! (ℝ, >) -/

namespace endorelation.real.gt
open Odbas

private theorem o' : Relations.Line (· < · : ℝ → ℝ → Prop) := Relations.line ℝ
private theorem o : Relations.Line (fun a b : ℝ => b < a) := o'.flip

theorem universal : ¬ Endorelation.Universal ((· > ·) : ℝ → ℝ → Prop) :=
  Relations.Open.not_universal o.toOpen

theorem empty : ¬ Endorelation.Empty ((· > ·) : ℝ → ℝ → Prop) := Relations.Open.not_empty o.toOpen

theorem identity : ¬ Endorelation.Identity ((· > ·) : ℝ → ℝ → Prop) :=
  Relations.Open.not_identity o.toOpen

theorem anti_identity : ¬ Endorelation.AntiIdentity ((· > ·) : ℝ → ℝ → Prop) :=
  Relations.Open.not_anti_identity o.toOpen

theorem reflexive : ¬ Endorelation.Reflexive ((· > ·) : ℝ → ℝ → Prop) :=
  Relations.Open.not_reflexive o.toOpen

theorem anti_reflexive : Endorelation.AntiReflexive ((· > ·) : ℝ → ℝ → Prop) :=
  Relations.Open.anti_reflexive o.toOpen

theorem coreflexive : ¬ Endorelation.Coreflexive ((· > ·) : ℝ → ℝ → Prop) :=
  Relations.Open.not_coreflexive o.toOpen

theorem anti_coreflexive : Endorelation.AntiCoreflexive ((· > ·) : ℝ → ℝ → Prop) :=
  Relations.Open.anti_coreflexive o.toOpen

theorem left_quasi_reflexive : ¬ Endorelation.LeftQuasiReflexive ((· > ·) : ℝ → ℝ → Prop) :=
  Relations.Open.not_left_quasi_reflexive o.toOpen

theorem right_quasi_reflexive : ¬ Endorelation.RightQuasiReflexive ((· > ·) : ℝ → ℝ → Prop) :=
  Relations.Open.not_right_quasi_reflexive o.toOpen

theorem symmetric : ¬ Endorelation.Symmetric ((· > ·) : ℝ → ℝ → Prop) :=
  Relations.Open.not_symmetric o.toOpen

theorem asymmetric : Endorelation.Asymmetric ((· > ·) : ℝ → ℝ → Prop) :=
  Relations.Open.asymmetric o.toOpen

theorem anti_symmetric : Endorelation.AntiSymmetric ((· > ·) : ℝ → ℝ → Prop) :=
  Relations.Open.anti_symmetric o.toOpen

theorem anti_asymmetric : Endorelation.AntiAsymmetric ((· > ·) : ℝ → ℝ → Prop) :=
  Relations.Open.anti_asymmetric o.toOpen

theorem transitive : Endorelation.Transitive ((· > ·) : ℝ → ℝ → Prop) :=
  Relations.Open.transitive o.toOpen

theorem anti_transitive : ¬ Endorelation.AntiTransitive ((· > ·) : ℝ → ℝ → Prop) :=
  Relations.Open.not_anti_transitive o.toOpen

theorem quasi_transitive : Endorelation.QuasiTransitive ((· > ·) : ℝ → ℝ → Prop) :=
  Relations.Open.quasi_transitive o.toOpen

theorem well_founded : ¬ Endorelation.WellFounded ((· > ·) : ℝ → ℝ → Prop) :=
  Relations.Open.not_well_founded o.toOpen

theorem left_total : Endorelation.LeftTotal ((· > ·) : ℝ → ℝ → Prop) :=
  Relations.Open.left_total o.toOpen

theorem right_total : Endorelation.RightTotal ((· > ·) : ℝ → ℝ → Prop) :=
  Relations.Open.right_total o.toOpen

theorem left_unique : ¬ Endorelation.LeftUnique ((· > ·) : ℝ → ℝ → Prop) :=
  Relations.Open.not_left_unique o.toOpen

theorem right_unique : ¬ Endorelation.RightUnique ((· > ·) : ℝ → ℝ → Prop) :=
  Relations.Open.not_right_unique o.toOpen

theorem left_euclidean : ¬ Endorelation.LeftEuclidean ((· > ·) : ℝ → ℝ → Prop) :=
  Relations.Open.not_left_euclidean o.toOpen

theorem right_euclidean : ¬ Endorelation.RightEuclidean ((· > ·) : ℝ → ℝ → Prop) :=
  Relations.Open.not_right_euclidean o.toOpen

theorem difunctional : ¬ Endorelation.Difunctional ((· > ·) : ℝ → ℝ → Prop) :=
  Relations.Open.not_difunctional o.toOpen

theorem dense : Endorelation.Dense ((· > ·) : ℝ → ℝ → Prop) := Relations.Open.dense o.toOpen

theorem comparable : ¬ Endorelation.Comparable ((· > ·) : ℝ → ℝ → Prop) :=
  Relations.Open.not_comparable o.toOpen

theorem incomparable : ¬ Endorelation.Incomparable ((· > ·) : ℝ → ℝ → Prop) :=
  Relations.Open.not_incomparable o.toOpen

theorem has_increasing_pair : ¬ Endorelation.HasIncreasingPair ((· > ·) : ℝ → ℝ → Prop) :=
  Relations.Open.not_has_increasing_pair o.toOpen

theorem has_least : ¬ Endorelation.HasLeast ((· > ·) : ℝ → ℝ → Prop) :=
  Relations.Open.not_has_least o.toOpen

theorem has_greatest : ¬ Endorelation.HasGreatest ((· > ·) : ℝ → ℝ → Prop) :=
  Relations.Open.not_has_greatest o.toOpen

theorem subsets_have_least : ¬ Endorelation.SubsetsHaveLeast ((· > ·) : ℝ → ℝ → Prop) :=
  Relations.Open.not_subsets_have_least o.toOpen

theorem cotransitive : Endorelation.Cotransitive ((· > ·) : ℝ → ℝ → Prop) :=
  Relations.Line.cotransitive o

theorem complete : Endorelation.Complete ((· > ·) : ℝ → ℝ → Prop) := Relations.Line.complete o

theorem transitivity_of_incomparability :
    Endorelation.TransitivityOfIncomparability ((· > ·) : ℝ → ℝ → Prop) :=
  Relations.Line.transitivity_of_incomparability o

theorem trichotomous : Endorelation.Trichotomous ((· > ·) : ℝ → ℝ → Prop) :=
  Relations.Line.trichotomous o

theorem ferrers : Endorelation.Ferrers ((· > ·) : ℝ → ℝ → Prop) := Relations.Line.ferrers o

theorem semitransitive : Endorelation.Semitransitive ((· > ·) : ℝ → ℝ → Prop) :=
  Relations.Line.semitransitive o

theorem upward_directed : Endorelation.UpwardDirected ((· > ·) : ℝ → ℝ → Prop) :=
  Relations.Line.upward_directed o

theorem downward_directed : Endorelation.DownwardDirected ((· > ·) : ℝ → ℝ → Prop) :=
  Relations.Line.downward_directed o

theorem set_like : Endorelation.SetLike ((· > ·) : ℝ → ℝ → Prop) := Endorelation.setLike _

end endorelation.real.gt
