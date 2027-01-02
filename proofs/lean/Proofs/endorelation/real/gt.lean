import Mathlib.Algebra.CharZero.Infinite
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Basic.Real.Basic
import Odbas.Moves
import Odbas.Relations

/-! (ℝ, >) -/

namespace endorelation.real.gt
open Odbas

private theorem o' : Relations.Line (· < · : ℝ → ℝ → Prop) := Relations.line ℝ
private theorem o : Relations.Line (fun a b : ℝ => b < a) := o'.flip

theorem universal : ¬ Endorelation.Universal ((· > ·) : ℝ → ℝ → Prop) :=
  Relations.Strict.not_universal o.toStrict

theorem empty : ¬ Endorelation.Empty ((· > ·) : ℝ → ℝ → Prop) := Relations.Pair.not_empty o.toPair

theorem identity : ¬ Endorelation.Identity ((· > ·) : ℝ → ℝ → Prop) :=
  Relations.Strict.not_identity o.toStrict

theorem anti_identity : ¬ Endorelation.AntiIdentity ((· > ·) : ℝ → ℝ → Prop) :=
  Relations.Pair.not_anti_identity o.toPair

theorem reflexive : ¬ Endorelation.Reflexive ((· > ·) : ℝ → ℝ → Prop) :=
  Relations.Strict.not_reflexive o.toStrict

theorem anti_reflexive : Endorelation.AntiReflexive ((· > ·) : ℝ → ℝ → Prop) :=
  Relations.Strict.anti_reflexive o.toStrict

theorem coreflexive : ¬ Endorelation.Coreflexive ((· > ·) : ℝ → ℝ → Prop) :=
  Relations.Pair.not_coreflexive o.toPair

theorem anti_coreflexive : Endorelation.AntiCoreflexive ((· > ·) : ℝ → ℝ → Prop) :=
  Relations.Strict.anti_coreflexive o.toStrict

theorem left_quasi_reflexive : ¬ Endorelation.LeftQuasiReflexive ((· > ·) : ℝ → ℝ → Prop) :=
  Relations.Pair.not_left_quasi_reflexive o.toPair

theorem right_quasi_reflexive : ¬ Endorelation.RightQuasiReflexive ((· > ·) : ℝ → ℝ → Prop) :=
  Relations.Pair.not_right_quasi_reflexive o.toPair

theorem symmetric : ¬ Endorelation.Symmetric ((· > ·) : ℝ → ℝ → Prop) :=
  Relations.Pair.not_symmetric o.toPair

theorem asymmetric : Endorelation.Asymmetric ((· > ·) : ℝ → ℝ → Prop) :=
  Relations.Strict.asymmetric o.toStrict

theorem anti_symmetric : Endorelation.AntiSymmetric ((· > ·) : ℝ → ℝ → Prop) :=
  Relations.Strict.anti_symmetric o.toStrict

theorem anti_asymmetric : Endorelation.AntiAsymmetric ((· > ·) : ℝ → ℝ → Prop) :=
  Relations.Strict.anti_asymmetric o.toStrict

theorem transitive : Endorelation.Transitive ((· > ·) : ℝ → ℝ → Prop) :=
  Relations.Strict.transitive o.toStrict

theorem anti_transitive : ¬ Endorelation.AntiTransitive ((· > ·) : ℝ → ℝ → Prop) :=
  Relations.Chain.not_anti_transitive o.toChain

theorem quasi_transitive : Endorelation.QuasiTransitive ((· > ·) : ℝ → ℝ → Prop) :=
  Relations.Strict.quasi_transitive o.toStrict

theorem well_founded : ¬ Endorelation.WellFounded ((· > ·) : ℝ → ℝ → Prop) :=
  Relations.Open.not_well_founded o.toOpen

theorem left_total : Endorelation.LeftTotal ((· > ·) : ℝ → ℝ → Prop) :=
  Relations.Open.left_total o.toOpen

theorem right_total : Endorelation.RightTotal ((· > ·) : ℝ → ℝ → Prop) :=
  Relations.Open.right_total o.toOpen

theorem left_unique : ¬ Endorelation.LeftUnique ((· > ·) : ℝ → ℝ → Prop) :=
  Relations.Chain.not_left_unique o.toChain

theorem right_unique : ¬ Endorelation.RightUnique ((· > ·) : ℝ → ℝ → Prop) :=
  Relations.Chain.not_right_unique o.toChain

theorem left_euclidean : ¬ Endorelation.LeftEuclidean ((· > ·) : ℝ → ℝ → Prop) :=
  Relations.Pair.not_left_euclidean o.toPair

theorem right_euclidean : ¬ Endorelation.RightEuclidean ((· > ·) : ℝ → ℝ → Prop) :=
  Relations.Pair.not_right_euclidean o.toPair

theorem difunctional : ¬ Endorelation.Difunctional ((· > ·) : ℝ → ℝ → Prop) :=
  Relations.Chain.not_difunctional o.toChain

theorem dense : Endorelation.Dense ((· > ·) : ℝ → ℝ → Prop) := Relations.Open.dense o.toOpen

theorem comparable : ¬ Endorelation.Comparable ((· > ·) : ℝ → ℝ → Prop) :=
  Relations.Strict.not_comparable o.toStrict

theorem incomparable : ¬ Endorelation.Incomparable ((· > ·) : ℝ → ℝ → Prop) :=
  Relations.Pair.not_incomparable o.toPair

theorem has_increasing_pair : ¬ Endorelation.HasIncreasingPair ((· > ·) : ℝ → ℝ → Prop) :=
  Relations.Strict.not_has_increasing_pair o.toStrict

theorem has_least : ¬ Endorelation.HasLeast ((· > ·) : ℝ → ℝ → Prop) :=
  Relations.Strict.not_has_least o.toStrict

theorem has_greatest : ¬ Endorelation.HasGreatest ((· > ·) : ℝ → ℝ → Prop) :=
  Relations.Strict.not_has_greatest o.toStrict

theorem subsets_have_least : ¬ Endorelation.SubsetsHaveLeast ((· > ·) : ℝ → ℝ → Prop) :=
  Relations.Strict.not_subsets_have_least o.toStrict

theorem cotransitive : Endorelation.Cotransitive ((· > ·) : ℝ → ℝ → Prop) :=
  Relations.Total.cotransitive o.toTotal

theorem complete : Endorelation.Complete ((· > ·) : ℝ → ℝ → Prop) := Relations.Total.complete o.toTotal

theorem transitivity_of_incomparability :
    Endorelation.TransitivityOfIncomparability ((· > ·) : ℝ → ℝ → Prop) :=
  Relations.Total.transitivity_of_incomparability o.toTotal

theorem trichotomous : Endorelation.Trichotomous ((· > ·) : ℝ → ℝ → Prop) :=
  Relations.Total.trichotomous o.toTotal

theorem ferrers : Endorelation.Ferrers ((· > ·) : ℝ → ℝ → Prop) := Relations.Total.ferrers o.toTotal

theorem semitransitive : Endorelation.Semitransitive ((· > ·) : ℝ → ℝ → Prop) :=
  Relations.Total.semitransitive o.toTotal

theorem upward_directed : Endorelation.UpwardDirected ((· > ·) : ℝ → ℝ → Prop) :=
  Relations.Line.upward_directed o

theorem downward_directed : Endorelation.DownwardDirected ((· > ·) : ℝ → ℝ → Prop) :=
  Relations.Line.downward_directed o

theorem set_like : Endorelation.SetLike ((· > ·) : ℝ → ℝ → Prop) := Endorelation.setLike _

theorem homogeneous : Endorelation.Homogeneous ((· > ·) : ℝ → ℝ → Prop) :=
  (Moves.even_group (S := ℝ)).gt

end endorelation.real.gt
