import Mathlib.Algebra.Order.Group.Int
import Mathlib.Data.Int.Interval
import Odbas.Between
import Odbas.Moves
import Odbas.PartOrders

/-! (ℤ*, >) -/

namespace endorelation.int_nonzero.gt
open Odbas

private theorem t : Relations.Total (fun a b : {x : ℤ // x ≠ 0} => b < a) := (Relations.less _).flip
private theorem c : Relations.Chain (fun a b : {x : ℤ // x ≠ 0} => b < a) := PartOrders.int_row.flip
private instance : Nonempty ({x : ℤ // x ≠ 0}) := c.some
private theorem up : ∀ a : {x : ℤ // x ≠ 0}, ∃ b, b < a := PartOrders.int_down
private theorem down : ∀ a : {x : ℤ // x ≠ 0}, ∃ b, a < b := PartOrders.int_up
private theorem gap : ¬ Endorelation.Dense (fun a b : {x : ℤ // x ≠ 0} => b < a) := fun h => PartOrders.int_gap fun a b k =>
  (h b a k).imp fun _ => And.symm
private theorem drop : ∃ x : ℕ → {x : ℤ // x ≠ 0}, ∀ i, (x i) < (x (i + 1)) := ⟨PartOrders.int_climb, PartOrders.int_climbs⟩

theorem universal :
    ¬ Endorelation.Universal ((· > ·) : {x : ℤ // x ≠ 0} → {x : ℤ // x ≠ 0} → Prop) :=
  Relations.Strict.not_universal t.toStrict

theorem empty : ¬ Endorelation.Empty ((· > ·) : {x : ℤ // x ≠ 0} → {x : ℤ // x ≠ 0} → Prop) :=
  Relations.Pair.not_empty c.toPair

theorem identity :
    ¬ Endorelation.Identity ((· > ·) : {x : ℤ // x ≠ 0} → {x : ℤ // x ≠ 0} → Prop) :=
  Relations.Strict.not_identity t.toStrict

theorem anti_identity :
    ¬ Endorelation.AntiIdentity ((· > ·) : {x : ℤ // x ≠ 0} → {x : ℤ // x ≠ 0} → Prop) :=
  Relations.Pair.not_anti_identity c.toPair

theorem reflexive :
    ¬ Endorelation.Reflexive ((· > ·) : {x : ℤ // x ≠ 0} → {x : ℤ // x ≠ 0} → Prop) :=
  Relations.Strict.not_reflexive t.toStrict

theorem anti_reflexive :
    Endorelation.AntiReflexive ((· > ·) : {x : ℤ // x ≠ 0} → {x : ℤ // x ≠ 0} → Prop) :=
  Relations.Strict.anti_reflexive t.toStrict

theorem coreflexive :
    ¬ Endorelation.Coreflexive ((· > ·) : {x : ℤ // x ≠ 0} → {x : ℤ // x ≠ 0} → Prop) :=
  Relations.Pair.not_coreflexive c.toPair

theorem anti_coreflexive :
    Endorelation.AntiCoreflexive ((· > ·) : {x : ℤ // x ≠ 0} → {x : ℤ // x ≠ 0} → Prop) :=
  Relations.Strict.anti_coreflexive t.toStrict

theorem left_quasi_reflexive :
    ¬ Endorelation.LeftQuasiReflexive ((· > ·) : {x : ℤ // x ≠ 0} → {x : ℤ // x ≠ 0} → Prop) :=
  Relations.Pair.not_left_quasi_reflexive c.toPair

theorem right_quasi_reflexive :
    ¬ Endorelation.RightQuasiReflexive ((· > ·) : {x : ℤ // x ≠ 0} → {x : ℤ // x ≠ 0} → Prop) :=
  Relations.Pair.not_right_quasi_reflexive c.toPair

theorem symmetric :
    ¬ Endorelation.Symmetric ((· > ·) : {x : ℤ // x ≠ 0} → {x : ℤ // x ≠ 0} → Prop) :=
  Relations.Pair.not_symmetric c.toPair

theorem asymmetric :
    Endorelation.Asymmetric ((· > ·) : {x : ℤ // x ≠ 0} → {x : ℤ // x ≠ 0} → Prop) :=
  Relations.Strict.asymmetric t.toStrict

theorem anti_symmetric :
    Endorelation.AntiSymmetric ((· > ·) : {x : ℤ // x ≠ 0} → {x : ℤ // x ≠ 0} → Prop) :=
  Relations.Strict.anti_symmetric t.toStrict

theorem anti_asymmetric :
    Endorelation.AntiAsymmetric ((· > ·) : {x : ℤ // x ≠ 0} → {x : ℤ // x ≠ 0} → Prop) :=
  Relations.Strict.anti_asymmetric t.toStrict

theorem transitive :
    Endorelation.Transitive ((· > ·) : {x : ℤ // x ≠ 0} → {x : ℤ // x ≠ 0} → Prop) :=
  Relations.Strict.transitive t.toStrict

theorem anti_transitive :
    ¬ Endorelation.AntiTransitive ((· > ·) : {x : ℤ // x ≠ 0} → {x : ℤ // x ≠ 0} → Prop) :=
  Relations.Chain.not_anti_transitive c

theorem quasi_transitive :
    Endorelation.QuasiTransitive ((· > ·) : {x : ℤ // x ≠ 0} → {x : ℤ // x ≠ 0} → Prop) :=
  Relations.Strict.quasi_transitive t.toStrict

theorem well_founded :
    ¬ Endorelation.WellFounded ((· > ·) : {x : ℤ // x ≠ 0} → {x : ℤ // x ≠ 0} → Prop) :=
  drop.elim (Relations.not_well_founded (R := fun a b => b < a))

theorem left_total :
    Endorelation.LeftTotal ((· > ·) : {x : ℤ // x ≠ 0} → {x : ℤ // x ≠ 0} → Prop) := up

theorem right_total :
    Endorelation.RightTotal ((· > ·) : {x : ℤ // x ≠ 0} → {x : ℤ // x ≠ 0} → Prop) := down

theorem left_unique :
    ¬ Endorelation.LeftUnique ((· > ·) : {x : ℤ // x ≠ 0} → {x : ℤ // x ≠ 0} → Prop) :=
  Relations.Chain.not_left_unique c

theorem right_unique :
    ¬ Endorelation.RightUnique ((· > ·) : {x : ℤ // x ≠ 0} → {x : ℤ // x ≠ 0} → Prop) :=
  Relations.Chain.not_right_unique c

theorem left_euclidean :
    ¬ Endorelation.LeftEuclidean ((· > ·) : {x : ℤ // x ≠ 0} → {x : ℤ // x ≠ 0} → Prop) :=
  Relations.Pair.not_left_euclidean c.toPair

theorem right_euclidean :
    ¬ Endorelation.RightEuclidean ((· > ·) : {x : ℤ // x ≠ 0} → {x : ℤ // x ≠ 0} → Prop) :=
  Relations.Pair.not_right_euclidean c.toPair

theorem difunctional :
    ¬ Endorelation.Difunctional ((· > ·) : {x : ℤ // x ≠ 0} → {x : ℤ // x ≠ 0} → Prop) :=
  Relations.Chain.not_difunctional c

theorem dense : ¬ Endorelation.Dense ((· > ·) : {x : ℤ // x ≠ 0} → {x : ℤ // x ≠ 0} → Prop) := gap

theorem comparable :
    ¬ Endorelation.Comparable ((· > ·) : {x : ℤ // x ≠ 0} → {x : ℤ // x ≠ 0} → Prop) :=
  Relations.Strict.not_comparable t.toStrict

theorem incomparable :
    ¬ Endorelation.Incomparable ((· > ·) : {x : ℤ // x ≠ 0} → {x : ℤ // x ≠ 0} → Prop) :=
  Relations.Pair.not_incomparable c.toPair

theorem has_increasing_pair :
    ¬ Endorelation.HasIncreasingPair ((· > ·) : {x : ℤ // x ≠ 0} → {x : ℤ // x ≠ 0} → Prop) :=
  Relations.Strict.not_has_increasing_pair t.toStrict

theorem has_least :
    ¬ Endorelation.HasLeast ((· > ·) : {x : ℤ // x ≠ 0} → {x : ℤ // x ≠ 0} → Prop) :=
  Relations.Strict.not_has_least t.toStrict

theorem has_greatest :
    ¬ Endorelation.HasGreatest ((· > ·) : {x : ℤ // x ≠ 0} → {x : ℤ // x ≠ 0} → Prop) :=
  Relations.Strict.not_has_greatest t.toStrict

theorem subsets_have_least :
    ¬ Endorelation.SubsetsHaveLeast ((· > ·) : {x : ℤ // x ≠ 0} → {x : ℤ // x ≠ 0} → Prop) :=
  Relations.Strict.not_subsets_have_least t.toStrict

theorem cotransitive :
    Endorelation.Cotransitive ((· > ·) : {x : ℤ // x ≠ 0} → {x : ℤ // x ≠ 0} → Prop) :=
  Relations.Total.cotransitive t

theorem complete : Endorelation.Complete ((· > ·) : {x : ℤ // x ≠ 0} → {x : ℤ // x ≠ 0} → Prop) :=
  Relations.Total.complete t

theorem transitivity_of_incomparability :
    Endorelation.TransitivityOfIncomparability ((· > ·) : {x : ℤ // x ≠ 0} → {x : ℤ // x ≠ 0} → Prop) :=
  Relations.Total.transitivity_of_incomparability t

theorem trichotomous :
    Endorelation.Trichotomous ((· > ·) : {x : ℤ // x ≠ 0} → {x : ℤ // x ≠ 0} → Prop) :=
  Relations.Total.trichotomous t

theorem ferrers : Endorelation.Ferrers ((· > ·) : {x : ℤ // x ≠ 0} → {x : ℤ // x ≠ 0} → Prop) :=
  Relations.Total.ferrers t

theorem semitransitive :
    Endorelation.Semitransitive ((· > ·) : {x : ℤ // x ≠ 0} → {x : ℤ // x ≠ 0} → Prop) :=
  Relations.Total.semitransitive t

theorem upward_directed :
    Endorelation.UpwardDirected ((· > ·) : {x : ℤ // x ≠ 0} → {x : ℤ // x ≠ 0} → Prop) :=
  t.upward_directed up

theorem downward_directed :
    Endorelation.DownwardDirected ((· > ·) : {x : ℤ // x ≠ 0} → {x : ℤ // x ≠ 0} → Prop) :=
  t.downward_directed down

theorem set_like : Endorelation.SetLike ((· > ·) : {x : ℤ // x ≠ 0} → {x : ℤ // x ≠ 0} → Prop) :=
  Endorelation.setLike _

theorem locally_finite :
    Endorelation.LocallyFinite ((· > ·) : {x : ℤ // x ≠ 0} → {x : ℤ // x ≠ 0} → Prop) :=
  Between.part (S := ℤ) Between.gt _

theorem homogeneous :
    Endorelation.Homogeneous ((· > ·) : {x : ℤ // x ≠ 0} → {x : ℤ // x ≠ 0} → Prop) :=
  (Moves.Even.rename Moves.int_nonzero Moves.even_group).gt

end endorelation.int_nonzero.gt
