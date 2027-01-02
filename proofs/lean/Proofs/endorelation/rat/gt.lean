import Mathlib.Algebra.CharZero.Infinite
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.Ring.Rat
import Odbas.Moves
import Odbas.Relations

/-! (ℚ, >) -/

namespace endorelation.rat.gt
open Odbas

private theorem o' : Relations.Line (· < · : ℚ → ℚ → Prop) := Relations.line ℚ
private theorem o : Relations.Line (fun a b : ℚ => b < a) := o'.flip

theorem universal : ¬ Endorelation.Universal ((· > ·) : ℚ → ℚ → Prop) :=
  Relations.Strict.not_universal o.toStrict

theorem empty : ¬ Endorelation.Empty ((· > ·) : ℚ → ℚ → Prop) := Relations.Pair.not_empty o.toPair

theorem identity : ¬ Endorelation.Identity ((· > ·) : ℚ → ℚ → Prop) :=
  Relations.Strict.not_identity o.toStrict

theorem anti_identity : ¬ Endorelation.AntiIdentity ((· > ·) : ℚ → ℚ → Prop) :=
  Relations.Pair.not_anti_identity o.toPair

theorem reflexive : ¬ Endorelation.Reflexive ((· > ·) : ℚ → ℚ → Prop) :=
  Relations.Strict.not_reflexive o.toStrict

theorem anti_reflexive : Endorelation.AntiReflexive ((· > ·) : ℚ → ℚ → Prop) :=
  Relations.Strict.anti_reflexive o.toStrict

theorem coreflexive : ¬ Endorelation.Coreflexive ((· > ·) : ℚ → ℚ → Prop) :=
  Relations.Pair.not_coreflexive o.toPair

theorem anti_coreflexive : Endorelation.AntiCoreflexive ((· > ·) : ℚ → ℚ → Prop) :=
  Relations.Strict.anti_coreflexive o.toStrict

theorem left_quasi_reflexive : ¬ Endorelation.LeftQuasiReflexive ((· > ·) : ℚ → ℚ → Prop) :=
  Relations.Pair.not_left_quasi_reflexive o.toPair

theorem right_quasi_reflexive : ¬ Endorelation.RightQuasiReflexive ((· > ·) : ℚ → ℚ → Prop) :=
  Relations.Pair.not_right_quasi_reflexive o.toPair

theorem symmetric : ¬ Endorelation.Symmetric ((· > ·) : ℚ → ℚ → Prop) :=
  Relations.Pair.not_symmetric o.toPair

theorem asymmetric : Endorelation.Asymmetric ((· > ·) : ℚ → ℚ → Prop) :=
  Relations.Strict.asymmetric o.toStrict

theorem anti_symmetric : Endorelation.AntiSymmetric ((· > ·) : ℚ → ℚ → Prop) :=
  Relations.Strict.anti_symmetric o.toStrict

theorem anti_asymmetric : Endorelation.AntiAsymmetric ((· > ·) : ℚ → ℚ → Prop) :=
  Relations.Strict.anti_asymmetric o.toStrict

theorem transitive : Endorelation.Transitive ((· > ·) : ℚ → ℚ → Prop) :=
  Relations.Strict.transitive o.toStrict

theorem anti_transitive : ¬ Endorelation.AntiTransitive ((· > ·) : ℚ → ℚ → Prop) :=
  Relations.Chain.not_anti_transitive o.toChain

theorem quasi_transitive : Endorelation.QuasiTransitive ((· > ·) : ℚ → ℚ → Prop) :=
  Relations.Strict.quasi_transitive o.toStrict

theorem well_founded : ¬ Endorelation.WellFounded ((· > ·) : ℚ → ℚ → Prop) :=
  Relations.Open.not_well_founded o.toOpen

theorem left_total : Endorelation.LeftTotal ((· > ·) : ℚ → ℚ → Prop) :=
  Relations.Open.left_total o.toOpen

theorem right_total : Endorelation.RightTotal ((· > ·) : ℚ → ℚ → Prop) :=
  Relations.Open.right_total o.toOpen

theorem left_unique : ¬ Endorelation.LeftUnique ((· > ·) : ℚ → ℚ → Prop) :=
  Relations.Chain.not_left_unique o.toChain

theorem right_unique : ¬ Endorelation.RightUnique ((· > ·) : ℚ → ℚ → Prop) :=
  Relations.Chain.not_right_unique o.toChain

theorem left_euclidean : ¬ Endorelation.LeftEuclidean ((· > ·) : ℚ → ℚ → Prop) :=
  Relations.Pair.not_left_euclidean o.toPair

theorem right_euclidean : ¬ Endorelation.RightEuclidean ((· > ·) : ℚ → ℚ → Prop) :=
  Relations.Pair.not_right_euclidean o.toPair

theorem difunctional : ¬ Endorelation.Difunctional ((· > ·) : ℚ → ℚ → Prop) :=
  Relations.Chain.not_difunctional o.toChain

theorem dense : Endorelation.Dense ((· > ·) : ℚ → ℚ → Prop) := Relations.Open.dense o.toOpen

theorem comparable : ¬ Endorelation.Comparable ((· > ·) : ℚ → ℚ → Prop) :=
  Relations.Strict.not_comparable o.toStrict

theorem incomparable : ¬ Endorelation.Incomparable ((· > ·) : ℚ → ℚ → Prop) :=
  Relations.Pair.not_incomparable o.toPair

theorem has_increasing_pair : ¬ Endorelation.HasIncreasingPair ((· > ·) : ℚ → ℚ → Prop) :=
  Relations.Strict.not_has_increasing_pair o.toStrict

theorem has_least : ¬ Endorelation.HasLeast ((· > ·) : ℚ → ℚ → Prop) :=
  Relations.Strict.not_has_least o.toStrict

theorem has_greatest : ¬ Endorelation.HasGreatest ((· > ·) : ℚ → ℚ → Prop) :=
  Relations.Strict.not_has_greatest o.toStrict

theorem subsets_have_least : ¬ Endorelation.SubsetsHaveLeast ((· > ·) : ℚ → ℚ → Prop) :=
  Relations.Strict.not_subsets_have_least o.toStrict

theorem cotransitive : Endorelation.Cotransitive ((· > ·) : ℚ → ℚ → Prop) :=
  Relations.Total.cotransitive o.toTotal

theorem complete : Endorelation.Complete ((· > ·) : ℚ → ℚ → Prop) := Relations.Total.complete o.toTotal

theorem transitivity_of_incomparability :
    Endorelation.TransitivityOfIncomparability ((· > ·) : ℚ → ℚ → Prop) :=
  Relations.Total.transitivity_of_incomparability o.toTotal

theorem trichotomous : Endorelation.Trichotomous ((· > ·) : ℚ → ℚ → Prop) :=
  Relations.Total.trichotomous o.toTotal

theorem ferrers : Endorelation.Ferrers ((· > ·) : ℚ → ℚ → Prop) := Relations.Total.ferrers o.toTotal

theorem semitransitive : Endorelation.Semitransitive ((· > ·) : ℚ → ℚ → Prop) :=
  Relations.Total.semitransitive o.toTotal

theorem upward_directed : Endorelation.UpwardDirected ((· > ·) : ℚ → ℚ → Prop) :=
  Relations.Line.upward_directed o

theorem downward_directed : Endorelation.DownwardDirected ((· > ·) : ℚ → ℚ → Prop) :=
  Relations.Line.downward_directed o

theorem set_like : Endorelation.SetLike ((· > ·) : ℚ → ℚ → Prop) := Endorelation.setLike _

theorem homogeneous : Endorelation.Homogeneous ((· > ·) : ℚ → ℚ → Prop) :=
  (Moves.even_group (S := ℚ)).gt

end endorelation.rat.gt
