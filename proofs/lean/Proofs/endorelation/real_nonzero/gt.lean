import Mathlib.Basic.Real.Basic
import Odbas.Moves
import Odbas.PartOrders
import Odbas.RelationMoves

/-! (ℝ*, >) -/

namespace endorelation.real_nonzero.gt
open Odbas

private theorem t : Relations.Total (fun a b : ℝˣ => b < a) := PartOrders.nonzero.toTotal.flip
private theorem c : Relations.Chain (fun a b : ℝˣ => b < a) := PartOrders.nonzero.toChain.flip
private theorem up : ∀ a : ℝˣ, ∃ b, b < a := PartOrders.nonzero.down
private theorem down : ∀ a : ℝˣ, ∃ b, a < b := PartOrders.nonzero.up
private theorem between : ∀ a b : ℝˣ, b < a → ∃ x, x < a ∧ b < x := fun _ _ h =>
  (PartOrders.nonzero.between h).imp fun _ => And.symm
private theorem drop : ∃ x : ℕ → ℝˣ, ∀ i, (x i) < (x (i + 1)) := c.toPair.descent between

theorem universal : ¬ Endorelation.Universal ((· > ·) : ℝˣ → ℝˣ → Prop) :=
  Relations.Strict.not_universal t.toStrict

theorem empty : ¬ Endorelation.Empty ((· > ·) : ℝˣ → ℝˣ → Prop) :=
  Relations.Pair.not_empty c.toPair

theorem identity : ¬ Endorelation.Identity ((· > ·) : ℝˣ → ℝˣ → Prop) :=
  Relations.Strict.not_identity t.toStrict

theorem anti_identity : ¬ Endorelation.AntiIdentity ((· > ·) : ℝˣ → ℝˣ → Prop) :=
  Relations.Pair.not_anti_identity c.toPair

theorem reflexive : ¬ Endorelation.Reflexive ((· > ·) : ℝˣ → ℝˣ → Prop) :=
  Relations.Strict.not_reflexive t.toStrict

theorem anti_reflexive : Endorelation.AntiReflexive ((· > ·) : ℝˣ → ℝˣ → Prop) :=
  Relations.Strict.anti_reflexive t.toStrict

theorem coreflexive : ¬ Endorelation.Coreflexive ((· > ·) : ℝˣ → ℝˣ → Prop) :=
  Relations.Pair.not_coreflexive c.toPair

theorem anti_coreflexive : Endorelation.AntiCoreflexive ((· > ·) : ℝˣ → ℝˣ → Prop) :=
  Relations.Strict.anti_coreflexive t.toStrict

theorem left_quasi_reflexive : ¬ Endorelation.LeftQuasiReflexive ((· > ·) : ℝˣ → ℝˣ → Prop) :=
  Relations.Pair.not_left_quasi_reflexive c.toPair

theorem right_quasi_reflexive : ¬ Endorelation.RightQuasiReflexive ((· > ·) : ℝˣ → ℝˣ → Prop) :=
  Relations.Pair.not_right_quasi_reflexive c.toPair

theorem symmetric : ¬ Endorelation.Symmetric ((· > ·) : ℝˣ → ℝˣ → Prop) :=
  Relations.Pair.not_symmetric c.toPair

theorem asymmetric : Endorelation.Asymmetric ((· > ·) : ℝˣ → ℝˣ → Prop) :=
  Relations.Strict.asymmetric t.toStrict

theorem anti_symmetric : Endorelation.AntiSymmetric ((· > ·) : ℝˣ → ℝˣ → Prop) :=
  Relations.Strict.anti_symmetric t.toStrict

theorem anti_asymmetric : Endorelation.AntiAsymmetric ((· > ·) : ℝˣ → ℝˣ → Prop) :=
  Relations.Strict.anti_asymmetric t.toStrict

theorem transitive : Endorelation.Transitive ((· > ·) : ℝˣ → ℝˣ → Prop) :=
  Relations.Strict.transitive t.toStrict

theorem anti_transitive : ¬ Endorelation.AntiTransitive ((· > ·) : ℝˣ → ℝˣ → Prop) :=
  Relations.Chain.not_anti_transitive c

theorem quasi_transitive : Endorelation.QuasiTransitive ((· > ·) : ℝˣ → ℝˣ → Prop) :=
  Relations.Strict.quasi_transitive t.toStrict

theorem well_founded : ¬ Endorelation.WellFounded ((· > ·) : ℝˣ → ℝˣ → Prop) :=
  drop.elim (Relations.not_well_founded (R := fun a b => b < a))

theorem left_total : Endorelation.LeftTotal ((· > ·) : ℝˣ → ℝˣ → Prop) := up

theorem right_total : Endorelation.RightTotal ((· > ·) : ℝˣ → ℝˣ → Prop) := down

theorem left_unique : ¬ Endorelation.LeftUnique ((· > ·) : ℝˣ → ℝˣ → Prop) :=
  Relations.Chain.not_left_unique c

theorem right_unique : ¬ Endorelation.RightUnique ((· > ·) : ℝˣ → ℝˣ → Prop) :=
  Relations.Chain.not_right_unique c

theorem left_euclidean : ¬ Endorelation.LeftEuclidean ((· > ·) : ℝˣ → ℝˣ → Prop) :=
  Relations.Pair.not_left_euclidean c.toPair

theorem right_euclidean : ¬ Endorelation.RightEuclidean ((· > ·) : ℝˣ → ℝˣ → Prop) :=
  Relations.Pair.not_right_euclidean c.toPair

theorem difunctional : ¬ Endorelation.Difunctional ((· > ·) : ℝˣ → ℝˣ → Prop) :=
  Relations.Chain.not_difunctional c

theorem dense : Endorelation.Dense ((· > ·) : ℝˣ → ℝˣ → Prop) := between

theorem comparable : ¬ Endorelation.Comparable ((· > ·) : ℝˣ → ℝˣ → Prop) :=
  Relations.Strict.not_comparable t.toStrict

theorem incomparable : ¬ Endorelation.Incomparable ((· > ·) : ℝˣ → ℝˣ → Prop) :=
  Relations.Pair.not_incomparable c.toPair

theorem has_increasing_pair : ¬ Endorelation.HasIncreasingPair ((· > ·) : ℝˣ → ℝˣ → Prop) :=
  Relations.Strict.not_has_increasing_pair t.toStrict

theorem has_least : ¬ Endorelation.HasLeast ((· > ·) : ℝˣ → ℝˣ → Prop) :=
  Relations.Strict.not_has_least t.toStrict

theorem has_greatest : ¬ Endorelation.HasGreatest ((· > ·) : ℝˣ → ℝˣ → Prop) :=
  Relations.Strict.not_has_greatest t.toStrict

theorem subsets_have_least : ¬ Endorelation.SubsetsHaveLeast ((· > ·) : ℝˣ → ℝˣ → Prop) :=
  Relations.Strict.not_subsets_have_least t.toStrict

theorem cotransitive : Endorelation.Cotransitive ((· > ·) : ℝˣ → ℝˣ → Prop) :=
  Relations.Total.cotransitive t

theorem complete : Endorelation.Complete ((· > ·) : ℝˣ → ℝˣ → Prop) := Relations.Total.complete t

theorem transitivity_of_incomparability :
    Endorelation.TransitivityOfIncomparability ((· > ·) : ℝˣ → ℝˣ → Prop) :=
  Relations.Total.transitivity_of_incomparability t

theorem trichotomous : Endorelation.Trichotomous ((· > ·) : ℝˣ → ℝˣ → Prop) :=
  Relations.Total.trichotomous t

theorem ferrers : Endorelation.Ferrers ((· > ·) : ℝˣ → ℝˣ → Prop) := Relations.Total.ferrers t

theorem semitransitive : Endorelation.Semitransitive ((· > ·) : ℝˣ → ℝˣ → Prop) :=
  Relations.Total.semitransitive t

theorem upward_directed : Endorelation.UpwardDirected ((· > ·) : ℝˣ → ℝˣ → Prop) :=
  t.upward_directed up

theorem downward_directed : Endorelation.DownwardDirected ((· > ·) : ℝˣ → ℝˣ → Prop) :=
  t.downward_directed down

theorem set_like : Endorelation.SetLike ((· > ·) : ℝˣ → ℝˣ → Prop) := Endorelation.setLike _

theorem homogeneous : ¬ Endorelation.Homogeneous ((· > ·) : ℝˣ → ℝˣ → Prop) :=
  fun h => Moves.real_nonzero (Moves.weak (fun _ _ => le_iff_lt_or_eq) (Moves.conv h))

theorem rigid : ¬ Endorelation.Rigid ((· > ·) : ℝˣ → ℝˣ → Prop) :=
  RelationMoves.units.conv.not_rigid

end endorelation.real_nonzero.gt
