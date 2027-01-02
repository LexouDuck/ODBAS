import Mathlib.Algebra.Order.Ring.Rat
import Odbas.NearMisses
import Odbas.PartOrders
import Odbas.RelationMoves

/-! (ℚ⁺, >) -/

namespace endorelation.rat_nonneg.gt
open Odbas

private theorem t : Relations.Total (fun a b : {x : ℚ // 0 ≤ x} => b < a) := (Relations.less _).flip
private theorem c : Relations.Chain (fun a b : {x : ℚ // 0 ≤ x} => b < a) := PartOrders.nonneg_row.flip
private instance : Nonempty ({x : ℚ // 0 ≤ x}) := c.some
private theorem top : ∀ a : {x : ℚ // 0 ≤ x}, ¬ a < ⟨0, le_rfl⟩ := PartOrders.nonneg_bottom
private theorem down : ∀ a : {x : ℚ // 0 ≤ x}, ∃ b, a < b := PartOrders.nonneg_up
private theorem between : ∀ a b : {x : ℚ // 0 ≤ x}, b < a → ∃ x, x < a ∧ b < x := fun a b h =>
  (PartOrders.nonneg_middle b a h).imp fun _ => And.symm
private theorem drop : ∃ x : ℕ → {x : ℚ // 0 ≤ x}, ∀ i, (x i) < (x (i + 1)) := c.toPair.descent between

theorem universal :
    ¬ Endorelation.Universal ((· > ·) : {x : ℚ // 0 ≤ x} → {x : ℚ // 0 ≤ x} → Prop) :=
  Relations.Strict.not_universal t.toStrict

theorem empty : ¬ Endorelation.Empty ((· > ·) : {x : ℚ // 0 ≤ x} → {x : ℚ // 0 ≤ x} → Prop) :=
  Relations.Pair.not_empty c.toPair

theorem identity :
    ¬ Endorelation.Identity ((· > ·) : {x : ℚ // 0 ≤ x} → {x : ℚ // 0 ≤ x} → Prop) :=
  Relations.Strict.not_identity t.toStrict

theorem anti_identity :
    ¬ Endorelation.AntiIdentity ((· > ·) : {x : ℚ // 0 ≤ x} → {x : ℚ // 0 ≤ x} → Prop) :=
  Relations.Pair.not_anti_identity c.toPair

theorem reflexive :
    ¬ Endorelation.Reflexive ((· > ·) : {x : ℚ // 0 ≤ x} → {x : ℚ // 0 ≤ x} → Prop) :=
  Relations.Strict.not_reflexive t.toStrict

theorem anti_reflexive :
    Endorelation.AntiReflexive ((· > ·) : {x : ℚ // 0 ≤ x} → {x : ℚ // 0 ≤ x} → Prop) :=
  Relations.Strict.anti_reflexive t.toStrict

theorem coreflexive :
    ¬ Endorelation.Coreflexive ((· > ·) : {x : ℚ // 0 ≤ x} → {x : ℚ // 0 ≤ x} → Prop) :=
  Relations.Pair.not_coreflexive c.toPair

theorem anti_coreflexive :
    Endorelation.AntiCoreflexive ((· > ·) : {x : ℚ // 0 ≤ x} → {x : ℚ // 0 ≤ x} → Prop) :=
  Relations.Strict.anti_coreflexive t.toStrict

theorem left_quasi_reflexive :
    ¬ Endorelation.LeftQuasiReflexive ((· > ·) : {x : ℚ // 0 ≤ x} → {x : ℚ // 0 ≤ x} → Prop) :=
  Relations.Pair.not_left_quasi_reflexive c.toPair

theorem right_quasi_reflexive :
    ¬ Endorelation.RightQuasiReflexive ((· > ·) : {x : ℚ // 0 ≤ x} → {x : ℚ // 0 ≤ x} → Prop) :=
  Relations.Pair.not_right_quasi_reflexive c.toPair

theorem symmetric :
    ¬ Endorelation.Symmetric ((· > ·) : {x : ℚ // 0 ≤ x} → {x : ℚ // 0 ≤ x} → Prop) :=
  Relations.Pair.not_symmetric c.toPair

theorem asymmetric :
    Endorelation.Asymmetric ((· > ·) : {x : ℚ // 0 ≤ x} → {x : ℚ // 0 ≤ x} → Prop) :=
  Relations.Strict.asymmetric t.toStrict

theorem anti_symmetric :
    Endorelation.AntiSymmetric ((· > ·) : {x : ℚ // 0 ≤ x} → {x : ℚ // 0 ≤ x} → Prop) :=
  Relations.Strict.anti_symmetric t.toStrict

theorem anti_asymmetric :
    Endorelation.AntiAsymmetric ((· > ·) : {x : ℚ // 0 ≤ x} → {x : ℚ // 0 ≤ x} → Prop) :=
  Relations.Strict.anti_asymmetric t.toStrict

theorem transitive :
    Endorelation.Transitive ((· > ·) : {x : ℚ // 0 ≤ x} → {x : ℚ // 0 ≤ x} → Prop) :=
  Relations.Strict.transitive t.toStrict

theorem anti_transitive :
    ¬ Endorelation.AntiTransitive ((· > ·) : {x : ℚ // 0 ≤ x} → {x : ℚ // 0 ≤ x} → Prop) :=
  Relations.Chain.not_anti_transitive c

theorem quasi_transitive :
    Endorelation.QuasiTransitive ((· > ·) : {x : ℚ // 0 ≤ x} → {x : ℚ // 0 ≤ x} → Prop) :=
  Relations.Strict.quasi_transitive t.toStrict

theorem well_founded :
    ¬ Endorelation.WellFounded ((· > ·) : {x : ℚ // 0 ≤ x} → {x : ℚ // 0 ≤ x} → Prop) :=
  drop.elim (Relations.not_well_founded (R := fun a b => b < a))

theorem left_total :
    ¬ Endorelation.LeftTotal ((· > ·) : {x : ℚ // 0 ≤ x} → {x : ℚ // 0 ≤ x} → Prop) :=
  Relations.not_left_total top

theorem left_total_except :
    Endorelation.Except.LeftTotal ((· > ·) : {x : ℚ // 0 ≤ x} → {x : ℚ // 0 ≤ x} → Prop) ⟨0, le_rfl⟩ :=
  t.left_total_except top

theorem right_total :
    Endorelation.RightTotal ((· > ·) : {x : ℚ // 0 ≤ x} → {x : ℚ // 0 ≤ x} → Prop) := down

theorem left_unique :
    ¬ Endorelation.LeftUnique ((· > ·) : {x : ℚ // 0 ≤ x} → {x : ℚ // 0 ≤ x} → Prop) :=
  Relations.Chain.not_left_unique c

theorem right_unique :
    ¬ Endorelation.RightUnique ((· > ·) : {x : ℚ // 0 ≤ x} → {x : ℚ // 0 ≤ x} → Prop) :=
  Relations.Chain.not_right_unique c

theorem left_euclidean :
    ¬ Endorelation.LeftEuclidean ((· > ·) : {x : ℚ // 0 ≤ x} → {x : ℚ // 0 ≤ x} → Prop) :=
  Relations.Pair.not_left_euclidean c.toPair

theorem right_euclidean :
    ¬ Endorelation.RightEuclidean ((· > ·) : {x : ℚ // 0 ≤ x} → {x : ℚ // 0 ≤ x} → Prop) :=
  Relations.Pair.not_right_euclidean c.toPair

theorem difunctional :
    ¬ Endorelation.Difunctional ((· > ·) : {x : ℚ // 0 ≤ x} → {x : ℚ // 0 ≤ x} → Prop) :=
  Relations.Chain.not_difunctional c

theorem dense : Endorelation.Dense ((· > ·) : {x : ℚ // 0 ≤ x} → {x : ℚ // 0 ≤ x} → Prop) :=
  between

theorem comparable :
    ¬ Endorelation.Comparable ((· > ·) : {x : ℚ // 0 ≤ x} → {x : ℚ // 0 ≤ x} → Prop) :=
  Relations.Strict.not_comparable t.toStrict

theorem incomparable :
    ¬ Endorelation.Incomparable ((· > ·) : {x : ℚ // 0 ≤ x} → {x : ℚ // 0 ≤ x} → Prop) :=
  Relations.Pair.not_incomparable c.toPair

theorem has_increasing_pair :
    ¬ Endorelation.HasIncreasingPair ((· > ·) : {x : ℚ // 0 ≤ x} → {x : ℚ // 0 ≤ x} → Prop) :=
  Relations.Strict.not_has_increasing_pair t.toStrict

theorem has_least :
    ¬ Endorelation.HasLeast ((· > ·) : {x : ℚ // 0 ≤ x} → {x : ℚ // 0 ≤ x} → Prop) :=
  Relations.Strict.not_has_least t.toStrict

theorem has_greatest :
    ¬ Endorelation.HasGreatest ((· > ·) : {x : ℚ // 0 ≤ x} → {x : ℚ // 0 ≤ x} → Prop) :=
  Relations.Strict.not_has_greatest t.toStrict

theorem has_greatest_except :
    Endorelation.Except.HasGreatest ((· > ·) : {x : ℚ // 0 ≤ x} → {x : ℚ // 0 ≤ x} → Prop) ⟨0, le_rfl⟩ :=
  t.has_greatest_except top

theorem subsets_have_least :
    ¬ Endorelation.SubsetsHaveLeast ((· > ·) : {x : ℚ // 0 ≤ x} → {x : ℚ // 0 ≤ x} → Prop) :=
  Relations.Strict.not_subsets_have_least t.toStrict

theorem cotransitive :
    Endorelation.Cotransitive ((· > ·) : {x : ℚ // 0 ≤ x} → {x : ℚ // 0 ≤ x} → Prop) :=
  Relations.Total.cotransitive t

theorem complete : Endorelation.Complete ((· > ·) : {x : ℚ // 0 ≤ x} → {x : ℚ // 0 ≤ x} → Prop) :=
  Relations.Total.complete t

theorem transitivity_of_incomparability :
    Endorelation.TransitivityOfIncomparability ((· > ·) : {x : ℚ // 0 ≤ x} → {x : ℚ // 0 ≤ x} → Prop) :=
  Relations.Total.transitivity_of_incomparability t

theorem trichotomous :
    Endorelation.Trichotomous ((· > ·) : {x : ℚ // 0 ≤ x} → {x : ℚ // 0 ≤ x} → Prop) :=
  Relations.Total.trichotomous t

theorem ferrers : Endorelation.Ferrers ((· > ·) : {x : ℚ // 0 ≤ x} → {x : ℚ // 0 ≤ x} → Prop) :=
  Relations.Total.ferrers t

theorem semitransitive :
    Endorelation.Semitransitive ((· > ·) : {x : ℚ // 0 ≤ x} → {x : ℚ // 0 ≤ x} → Prop) :=
  Relations.Total.semitransitive t

theorem upward_directed :
    ¬ Endorelation.UpwardDirected ((· > ·) : {x : ℚ // 0 ≤ x} → {x : ℚ // 0 ≤ x} → Prop) :=
  Relations.not_upward_directed top

theorem upward_directed_except :
    Endorelation.Except.UpwardDirected ((· > ·) : {x : ℚ // 0 ≤ x} → {x : ℚ // 0 ≤ x} → Prop) ⟨0, le_rfl⟩ :=
  t.upward_directed_except top

theorem downward_directed :
    Endorelation.DownwardDirected ((· > ·) : {x : ℚ // 0 ≤ x} → {x : ℚ // 0 ≤ x} → Prop) :=
  t.downward_directed down

theorem set_like : Endorelation.SetLike ((· > ·) : {x : ℚ // 0 ≤ x} → {x : ℚ // 0 ≤ x} → Prop) :=
  Endorelation.setLike _

theorem rigid : ¬ Endorelation.Rigid ((· > ·) : {x : ℚ // 0 ≤ x} → {x : ℚ // 0 ≤ x} → Prop) :=
  (RelationMoves.nonneg (K := ℚ)).conv.not_rigid

end endorelation.rat_nonneg.gt
