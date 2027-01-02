import Mathlib.Algebra.Order.Ring.Rat
import Odbas.Moves
import Odbas.PartOrders

/-! (ℚ*, <) -/

namespace endorelation.rat_nonzero.lt
open Odbas

private theorem t : Relations.Total (· < · : ℚˣ → ℚˣ → Prop) := PartOrders.nonzero.toTotal
private theorem c : Relations.Chain (· < · : ℚˣ → ℚˣ → Prop) := PartOrders.nonzero.toChain
private theorem up : ∀ a : ℚˣ, ∃ b, a < b := PartOrders.nonzero.up
private theorem down : ∀ a : ℚˣ, ∃ b, b < a := PartOrders.nonzero.down
private theorem between : ∀ a b : ℚˣ, a < b → ∃ x, a < x ∧ x < b := fun _ _ => PartOrders.nonzero.between
private theorem drop : ∃ x : ℕ → ℚˣ, ∀ i, (x (i + 1)) < (x i) := c.toPair.descent between

theorem universal : ¬ Endorelation.Universal ((· < ·) : ℚˣ → ℚˣ → Prop) :=
  Relations.Strict.not_universal t.toStrict

theorem empty : ¬ Endorelation.Empty ((· < ·) : ℚˣ → ℚˣ → Prop) :=
  Relations.Pair.not_empty c.toPair

theorem identity : ¬ Endorelation.Identity ((· < ·) : ℚˣ → ℚˣ → Prop) :=
  Relations.Strict.not_identity t.toStrict

theorem anti_identity : ¬ Endorelation.AntiIdentity ((· < ·) : ℚˣ → ℚˣ → Prop) :=
  Relations.Pair.not_anti_identity c.toPair

theorem reflexive : ¬ Endorelation.Reflexive ((· < ·) : ℚˣ → ℚˣ → Prop) :=
  Relations.Strict.not_reflexive t.toStrict

theorem anti_reflexive : Endorelation.AntiReflexive ((· < ·) : ℚˣ → ℚˣ → Prop) :=
  Relations.Strict.anti_reflexive t.toStrict

theorem coreflexive : ¬ Endorelation.Coreflexive ((· < ·) : ℚˣ → ℚˣ → Prop) :=
  Relations.Pair.not_coreflexive c.toPair

theorem anti_coreflexive : Endorelation.AntiCoreflexive ((· < ·) : ℚˣ → ℚˣ → Prop) :=
  Relations.Strict.anti_coreflexive t.toStrict

theorem left_quasi_reflexive : ¬ Endorelation.LeftQuasiReflexive ((· < ·) : ℚˣ → ℚˣ → Prop) :=
  Relations.Pair.not_left_quasi_reflexive c.toPair

theorem right_quasi_reflexive : ¬ Endorelation.RightQuasiReflexive ((· < ·) : ℚˣ → ℚˣ → Prop) :=
  Relations.Pair.not_right_quasi_reflexive c.toPair

theorem symmetric : ¬ Endorelation.Symmetric ((· < ·) : ℚˣ → ℚˣ → Prop) :=
  Relations.Pair.not_symmetric c.toPair

theorem asymmetric : Endorelation.Asymmetric ((· < ·) : ℚˣ → ℚˣ → Prop) :=
  Relations.Strict.asymmetric t.toStrict

theorem anti_symmetric : Endorelation.AntiSymmetric ((· < ·) : ℚˣ → ℚˣ → Prop) :=
  Relations.Strict.anti_symmetric t.toStrict

theorem anti_asymmetric : Endorelation.AntiAsymmetric ((· < ·) : ℚˣ → ℚˣ → Prop) :=
  Relations.Strict.anti_asymmetric t.toStrict

theorem transitive : Endorelation.Transitive ((· < ·) : ℚˣ → ℚˣ → Prop) :=
  Relations.Strict.transitive t.toStrict

theorem anti_transitive : ¬ Endorelation.AntiTransitive ((· < ·) : ℚˣ → ℚˣ → Prop) :=
  Relations.Chain.not_anti_transitive c

theorem quasi_transitive : Endorelation.QuasiTransitive ((· < ·) : ℚˣ → ℚˣ → Prop) :=
  Relations.Strict.quasi_transitive t.toStrict

theorem well_founded : ¬ Endorelation.WellFounded ((· < ·) : ℚˣ → ℚˣ → Prop) :=
  drop.elim Relations.not_well_founded

theorem left_total : Endorelation.LeftTotal ((· < ·) : ℚˣ → ℚˣ → Prop) := up

theorem right_total : Endorelation.RightTotal ((· < ·) : ℚˣ → ℚˣ → Prop) := down

theorem left_unique : ¬ Endorelation.LeftUnique ((· < ·) : ℚˣ → ℚˣ → Prop) :=
  Relations.Chain.not_left_unique c

theorem right_unique : ¬ Endorelation.RightUnique ((· < ·) : ℚˣ → ℚˣ → Prop) :=
  Relations.Chain.not_right_unique c

theorem left_euclidean : ¬ Endorelation.LeftEuclidean ((· < ·) : ℚˣ → ℚˣ → Prop) :=
  Relations.Pair.not_left_euclidean c.toPair

theorem right_euclidean : ¬ Endorelation.RightEuclidean ((· < ·) : ℚˣ → ℚˣ → Prop) :=
  Relations.Pair.not_right_euclidean c.toPair

theorem difunctional : ¬ Endorelation.Difunctional ((· < ·) : ℚˣ → ℚˣ → Prop) :=
  Relations.Chain.not_difunctional c

theorem dense : Endorelation.Dense ((· < ·) : ℚˣ → ℚˣ → Prop) := between

theorem comparable : ¬ Endorelation.Comparable ((· < ·) : ℚˣ → ℚˣ → Prop) :=
  Relations.Strict.not_comparable t.toStrict

theorem incomparable : ¬ Endorelation.Incomparable ((· < ·) : ℚˣ → ℚˣ → Prop) :=
  Relations.Pair.not_incomparable c.toPair

theorem has_increasing_pair : ¬ Endorelation.HasIncreasingPair ((· < ·) : ℚˣ → ℚˣ → Prop) :=
  Relations.Strict.not_has_increasing_pair t.toStrict

theorem has_least : ¬ Endorelation.HasLeast ((· < ·) : ℚˣ → ℚˣ → Prop) :=
  Relations.Strict.not_has_least t.toStrict

theorem has_greatest : ¬ Endorelation.HasGreatest ((· < ·) : ℚˣ → ℚˣ → Prop) :=
  Relations.Strict.not_has_greatest t.toStrict

theorem subsets_have_least : ¬ Endorelation.SubsetsHaveLeast ((· < ·) : ℚˣ → ℚˣ → Prop) :=
  Relations.Strict.not_subsets_have_least t.toStrict

theorem cotransitive : Endorelation.Cotransitive ((· < ·) : ℚˣ → ℚˣ → Prop) :=
  Relations.Total.cotransitive t

theorem complete : Endorelation.Complete ((· < ·) : ℚˣ → ℚˣ → Prop) := Relations.Total.complete t

theorem transitivity_of_incomparability :
    Endorelation.TransitivityOfIncomparability ((· < ·) : ℚˣ → ℚˣ → Prop) :=
  Relations.Total.transitivity_of_incomparability t

theorem trichotomous : Endorelation.Trichotomous ((· < ·) : ℚˣ → ℚˣ → Prop) :=
  Relations.Total.trichotomous t

theorem ferrers : Endorelation.Ferrers ((· < ·) : ℚˣ → ℚˣ → Prop) := Relations.Total.ferrers t

theorem semitransitive : Endorelation.Semitransitive ((· < ·) : ℚˣ → ℚˣ → Prop) :=
  Relations.Total.semitransitive t

theorem upward_directed : Endorelation.UpwardDirected ((· < ·) : ℚˣ → ℚˣ → Prop) :=
  t.upward_directed up

theorem downward_directed : Endorelation.DownwardDirected ((· < ·) : ℚˣ → ℚˣ → Prop) :=
  t.downward_directed down

theorem set_like : Endorelation.SetLike ((· < ·) : ℚˣ → ℚˣ → Prop) := Endorelation.setLike _

theorem homogeneous : Endorelation.Homogeneous ((· < ·) : ℚˣ → ℚˣ → Prop) :=
  Moves.even_rat_nonzero.lt

end endorelation.rat_nonzero.lt
