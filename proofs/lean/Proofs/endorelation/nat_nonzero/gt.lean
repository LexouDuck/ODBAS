import Mathlib.Order.Interval.Finset.Nat
import Odbas.Between
import Odbas.NearMisses
import Odbas.PartOrders

/-! (ℕ*, >) -/

namespace endorelation.nat_nonzero.gt
open Odbas

private theorem t : Relations.Total (fun a b : {x : ℕ // x ≠ 0} => b < a) := (Relations.less _).flip
private theorem c : Relations.Chain (fun a b : {x : ℕ // x ≠ 0} => b < a) := PartOrders.nat_row.flip
private instance : Nonempty ({x : ℕ // x ≠ 0}) := c.some
private theorem top : ∀ a : {x : ℕ // x ≠ 0}, ¬ a < ⟨1, by decide⟩ := PartOrders.nat_bottom
private theorem down : ∀ a : {x : ℕ // x ≠ 0}, ∃ b, a < b := PartOrders.nat_up
private theorem gap : ¬ Endorelation.Dense (fun a b : {x : ℕ // x ≠ 0} => b < a) := fun h => PartOrders.nat_gap fun a b k =>
  (h b a k).imp fun _ => And.symm
private theorem drop : ∃ x : ℕ → {x : ℕ // x ≠ 0}, ∀ i, (x i) < (x (i + 1)) := ⟨PartOrders.nat_climb, PartOrders.nat_climbs⟩

theorem universal :
    ¬ Endorelation.Universal ((· > ·) : {x : ℕ // x ≠ 0} → {x : ℕ // x ≠ 0} → Prop) :=
  Relations.Strict.not_universal t.toStrict

theorem empty : ¬ Endorelation.Empty ((· > ·) : {x : ℕ // x ≠ 0} → {x : ℕ // x ≠ 0} → Prop) :=
  Relations.Pair.not_empty c.toPair

theorem identity :
    ¬ Endorelation.Identity ((· > ·) : {x : ℕ // x ≠ 0} → {x : ℕ // x ≠ 0} → Prop) :=
  Relations.Strict.not_identity t.toStrict

theorem anti_identity :
    ¬ Endorelation.AntiIdentity ((· > ·) : {x : ℕ // x ≠ 0} → {x : ℕ // x ≠ 0} → Prop) :=
  Relations.Pair.not_anti_identity c.toPair

theorem reflexive :
    ¬ Endorelation.Reflexive ((· > ·) : {x : ℕ // x ≠ 0} → {x : ℕ // x ≠ 0} → Prop) :=
  Relations.Strict.not_reflexive t.toStrict

theorem anti_reflexive :
    Endorelation.AntiReflexive ((· > ·) : {x : ℕ // x ≠ 0} → {x : ℕ // x ≠ 0} → Prop) :=
  Relations.Strict.anti_reflexive t.toStrict

theorem coreflexive :
    ¬ Endorelation.Coreflexive ((· > ·) : {x : ℕ // x ≠ 0} → {x : ℕ // x ≠ 0} → Prop) :=
  Relations.Pair.not_coreflexive c.toPair

theorem anti_coreflexive :
    Endorelation.AntiCoreflexive ((· > ·) : {x : ℕ // x ≠ 0} → {x : ℕ // x ≠ 0} → Prop) :=
  Relations.Strict.anti_coreflexive t.toStrict

theorem left_quasi_reflexive :
    ¬ Endorelation.LeftQuasiReflexive ((· > ·) : {x : ℕ // x ≠ 0} → {x : ℕ // x ≠ 0} → Prop) :=
  Relations.Pair.not_left_quasi_reflexive c.toPair

theorem right_quasi_reflexive :
    ¬ Endorelation.RightQuasiReflexive ((· > ·) : {x : ℕ // x ≠ 0} → {x : ℕ // x ≠ 0} → Prop) :=
  Relations.Pair.not_right_quasi_reflexive c.toPair

theorem symmetric :
    ¬ Endorelation.Symmetric ((· > ·) : {x : ℕ // x ≠ 0} → {x : ℕ // x ≠ 0} → Prop) :=
  Relations.Pair.not_symmetric c.toPair

theorem asymmetric :
    Endorelation.Asymmetric ((· > ·) : {x : ℕ // x ≠ 0} → {x : ℕ // x ≠ 0} → Prop) :=
  Relations.Strict.asymmetric t.toStrict

theorem anti_symmetric :
    Endorelation.AntiSymmetric ((· > ·) : {x : ℕ // x ≠ 0} → {x : ℕ // x ≠ 0} → Prop) :=
  Relations.Strict.anti_symmetric t.toStrict

theorem anti_asymmetric :
    Endorelation.AntiAsymmetric ((· > ·) : {x : ℕ // x ≠ 0} → {x : ℕ // x ≠ 0} → Prop) :=
  Relations.Strict.anti_asymmetric t.toStrict

theorem transitive :
    Endorelation.Transitive ((· > ·) : {x : ℕ // x ≠ 0} → {x : ℕ // x ≠ 0} → Prop) :=
  Relations.Strict.transitive t.toStrict

theorem anti_transitive :
    ¬ Endorelation.AntiTransitive ((· > ·) : {x : ℕ // x ≠ 0} → {x : ℕ // x ≠ 0} → Prop) :=
  Relations.Chain.not_anti_transitive c

theorem quasi_transitive :
    Endorelation.QuasiTransitive ((· > ·) : {x : ℕ // x ≠ 0} → {x : ℕ // x ≠ 0} → Prop) :=
  Relations.Strict.quasi_transitive t.toStrict

theorem well_founded :
    ¬ Endorelation.WellFounded ((· > ·) : {x : ℕ // x ≠ 0} → {x : ℕ // x ≠ 0} → Prop) :=
  drop.elim (Relations.not_well_founded (R := fun a b => b < a))

theorem left_total :
    ¬ Endorelation.LeftTotal ((· > ·) : {x : ℕ // x ≠ 0} → {x : ℕ // x ≠ 0} → Prop) :=
  Relations.not_left_total top

theorem left_total_except :
    Endorelation.Except.LeftTotal ((· > ·) : {x : ℕ // x ≠ 0} → {x : ℕ // x ≠ 0} → Prop) ⟨1, by decide⟩ :=
  t.left_total_except top

theorem right_total :
    Endorelation.RightTotal ((· > ·) : {x : ℕ // x ≠ 0} → {x : ℕ // x ≠ 0} → Prop) := down

theorem left_unique :
    ¬ Endorelation.LeftUnique ((· > ·) : {x : ℕ // x ≠ 0} → {x : ℕ // x ≠ 0} → Prop) :=
  Relations.Chain.not_left_unique c

theorem right_unique :
    ¬ Endorelation.RightUnique ((· > ·) : {x : ℕ // x ≠ 0} → {x : ℕ // x ≠ 0} → Prop) :=
  Relations.Chain.not_right_unique c

theorem left_euclidean :
    ¬ Endorelation.LeftEuclidean ((· > ·) : {x : ℕ // x ≠ 0} → {x : ℕ // x ≠ 0} → Prop) :=
  Relations.Pair.not_left_euclidean c.toPair

theorem right_euclidean :
    ¬ Endorelation.RightEuclidean ((· > ·) : {x : ℕ // x ≠ 0} → {x : ℕ // x ≠ 0} → Prop) :=
  Relations.Pair.not_right_euclidean c.toPair

theorem difunctional :
    ¬ Endorelation.Difunctional ((· > ·) : {x : ℕ // x ≠ 0} → {x : ℕ // x ≠ 0} → Prop) :=
  Relations.Chain.not_difunctional c

theorem dense : ¬ Endorelation.Dense ((· > ·) : {x : ℕ // x ≠ 0} → {x : ℕ // x ≠ 0} → Prop) := gap

theorem comparable :
    ¬ Endorelation.Comparable ((· > ·) : {x : ℕ // x ≠ 0} → {x : ℕ // x ≠ 0} → Prop) :=
  Relations.Strict.not_comparable t.toStrict

theorem incomparable :
    ¬ Endorelation.Incomparable ((· > ·) : {x : ℕ // x ≠ 0} → {x : ℕ // x ≠ 0} → Prop) :=
  Relations.Pair.not_incomparable c.toPair

theorem has_increasing_pair :
    ¬ Endorelation.HasIncreasingPair ((· > ·) : {x : ℕ // x ≠ 0} → {x : ℕ // x ≠ 0} → Prop) :=
  Relations.Strict.not_has_increasing_pair t.toStrict

theorem has_least :
    ¬ Endorelation.HasLeast ((· > ·) : {x : ℕ // x ≠ 0} → {x : ℕ // x ≠ 0} → Prop) :=
  Relations.Strict.not_has_least t.toStrict

theorem has_greatest :
    ¬ Endorelation.HasGreatest ((· > ·) : {x : ℕ // x ≠ 0} → {x : ℕ // x ≠ 0} → Prop) :=
  Relations.Strict.not_has_greatest t.toStrict

theorem has_greatest_except :
    Endorelation.Except.HasGreatest ((· > ·) : {x : ℕ // x ≠ 0} → {x : ℕ // x ≠ 0} → Prop) ⟨1, by decide⟩ :=
  t.has_greatest_except top

theorem subsets_have_least :
    ¬ Endorelation.SubsetsHaveLeast ((· > ·) : {x : ℕ // x ≠ 0} → {x : ℕ // x ≠ 0} → Prop) :=
  Relations.Strict.not_subsets_have_least t.toStrict

theorem cotransitive :
    Endorelation.Cotransitive ((· > ·) : {x : ℕ // x ≠ 0} → {x : ℕ // x ≠ 0} → Prop) :=
  Relations.Total.cotransitive t

theorem complete : Endorelation.Complete ((· > ·) : {x : ℕ // x ≠ 0} → {x : ℕ // x ≠ 0} → Prop) :=
  Relations.Total.complete t

theorem transitivity_of_incomparability :
    Endorelation.TransitivityOfIncomparability ((· > ·) : {x : ℕ // x ≠ 0} → {x : ℕ // x ≠ 0} → Prop) :=
  Relations.Total.transitivity_of_incomparability t

theorem trichotomous :
    Endorelation.Trichotomous ((· > ·) : {x : ℕ // x ≠ 0} → {x : ℕ // x ≠ 0} → Prop) :=
  Relations.Total.trichotomous t

theorem ferrers : Endorelation.Ferrers ((· > ·) : {x : ℕ // x ≠ 0} → {x : ℕ // x ≠ 0} → Prop) :=
  Relations.Total.ferrers t

theorem semitransitive :
    Endorelation.Semitransitive ((· > ·) : {x : ℕ // x ≠ 0} → {x : ℕ // x ≠ 0} → Prop) :=
  Relations.Total.semitransitive t

theorem upward_directed :
    ¬ Endorelation.UpwardDirected ((· > ·) : {x : ℕ // x ≠ 0} → {x : ℕ // x ≠ 0} → Prop) :=
  Relations.not_upward_directed top

theorem upward_directed_except :
    Endorelation.Except.UpwardDirected ((· > ·) : {x : ℕ // x ≠ 0} → {x : ℕ // x ≠ 0} → Prop) ⟨1, by decide⟩ :=
  t.upward_directed_except top

theorem downward_directed :
    Endorelation.DownwardDirected ((· > ·) : {x : ℕ // x ≠ 0} → {x : ℕ // x ≠ 0} → Prop) :=
  t.downward_directed down

theorem set_like : Endorelation.SetLike ((· > ·) : {x : ℕ // x ≠ 0} → {x : ℕ // x ≠ 0} → Prop) :=
  Endorelation.setLike _

theorem locally_finite :
    Endorelation.LocallyFinite ((· > ·) : {x : ℕ // x ≠ 0} → {x : ℕ // x ≠ 0} → Prop) :=
  Between.part (S := ℕ) Between.gt _

theorem conversely_well_founded :
    Endorelation.ConverselyWellFounded ((· > ·) : {x : ℕ // x ≠ 0} → {x : ℕ // x ≠ 0} → Prop) :=
  fun Z ⟨x, h⟩ => by
    obtain ⟨m, k, l⟩ := (wellFounded_lt (α := {x : ℕ // x ≠ 0})).has_min {a | Z a} ⟨x, h⟩
    exact ⟨m, k, fun n => l n⟩

end endorelation.nat_nonzero.gt
