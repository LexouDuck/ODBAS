import Mathlib.Basic.Real.Basic
import Odbas.NearMisses
import Odbas.PartOrders
import Odbas.RelationMoves

/-! ([-1;1], >) -/

namespace endorelation.interval_11.gt
open Odbas

private theorem t : Relations.Total (fun a b : {x : ℝ // -1 ≤ x ∧ x ≤ 1} => b < a) := (Relations.less _).flip
private theorem c : Relations.Chain (fun a b : {x : ℝ // -1 ≤ x ∧ x ≤ 1} => b < a) := (PartOrders.interval_row (by norm_num)).flip
private instance : Nonempty ({x : ℝ // -1 ≤ x ∧ x ≤ 1}) := c.some
private theorem top : ∀ a : {x : ℝ // -1 ≤ x ∧ x ≤ 1}, ¬ a < ⟨-1, le_rfl, by norm_num⟩ := PartOrders.interval_bottom
private theorem bottom : ∀ a : {x : ℝ // -1 ≤ x ∧ x ≤ 1}, ¬ ⟨1, by norm_num, le_rfl⟩ < a := PartOrders.interval_top
private theorem between : ∀ a b : {x : ℝ // -1 ≤ x ∧ x ≤ 1}, b < a → ∃ x, x < a ∧ b < x := fun a b h =>
  (PartOrders.interval_middle b a h).imp fun _ => And.symm
private theorem drop : ∃ x : ℕ → {x : ℝ // -1 ≤ x ∧ x ≤ 1}, ∀ i, (x i) < (x (i + 1)) := c.toPair.descent between

theorem universal :
    ¬ Endorelation.Universal ((· > ·) : {x : ℝ // -1 ≤ x ∧ x ≤ 1} → {x : ℝ // -1 ≤ x ∧ x ≤ 1} → Prop) :=
  Relations.Strict.not_universal t.toStrict

theorem empty :
    ¬ Endorelation.Empty ((· > ·) : {x : ℝ // -1 ≤ x ∧ x ≤ 1} → {x : ℝ // -1 ≤ x ∧ x ≤ 1} → Prop) :=
  Relations.Pair.not_empty c.toPair

theorem identity :
    ¬ Endorelation.Identity ((· > ·) : {x : ℝ // -1 ≤ x ∧ x ≤ 1} → {x : ℝ // -1 ≤ x ∧ x ≤ 1} → Prop) :=
  Relations.Strict.not_identity t.toStrict

theorem anti_identity :
    ¬ Endorelation.AntiIdentity ((· > ·) : {x : ℝ // -1 ≤ x ∧ x ≤ 1} → {x : ℝ // -1 ≤ x ∧ x ≤ 1} → Prop) :=
  Relations.Pair.not_anti_identity c.toPair

theorem reflexive :
    ¬ Endorelation.Reflexive ((· > ·) : {x : ℝ // -1 ≤ x ∧ x ≤ 1} → {x : ℝ // -1 ≤ x ∧ x ≤ 1} → Prop) :=
  Relations.Strict.not_reflexive t.toStrict

theorem anti_reflexive :
    Endorelation.AntiReflexive ((· > ·) : {x : ℝ // -1 ≤ x ∧ x ≤ 1} → {x : ℝ // -1 ≤ x ∧ x ≤ 1} → Prop) :=
  Relations.Strict.anti_reflexive t.toStrict

theorem coreflexive :
    ¬ Endorelation.Coreflexive ((· > ·) : {x : ℝ // -1 ≤ x ∧ x ≤ 1} → {x : ℝ // -1 ≤ x ∧ x ≤ 1} → Prop) :=
  Relations.Pair.not_coreflexive c.toPair

theorem anti_coreflexive :
    Endorelation.AntiCoreflexive ((· > ·) : {x : ℝ // -1 ≤ x ∧ x ≤ 1} → {x : ℝ // -1 ≤ x ∧ x ≤ 1} → Prop) :=
  Relations.Strict.anti_coreflexive t.toStrict

theorem left_quasi_reflexive :
    ¬ Endorelation.LeftQuasiReflexive ((· > ·) : {x : ℝ // -1 ≤ x ∧ x ≤ 1} → {x : ℝ // -1 ≤ x ∧ x ≤ 1} → Prop) :=
  Relations.Pair.not_left_quasi_reflexive c.toPair

theorem right_quasi_reflexive :
    ¬ Endorelation.RightQuasiReflexive ((· > ·) : {x : ℝ // -1 ≤ x ∧ x ≤ 1} → {x : ℝ // -1 ≤ x ∧ x ≤ 1} → Prop) :=
  Relations.Pair.not_right_quasi_reflexive c.toPair

theorem symmetric :
    ¬ Endorelation.Symmetric ((· > ·) : {x : ℝ // -1 ≤ x ∧ x ≤ 1} → {x : ℝ // -1 ≤ x ∧ x ≤ 1} → Prop) :=
  Relations.Pair.not_symmetric c.toPair

theorem asymmetric :
    Endorelation.Asymmetric ((· > ·) : {x : ℝ // -1 ≤ x ∧ x ≤ 1} → {x : ℝ // -1 ≤ x ∧ x ≤ 1} → Prop) :=
  Relations.Strict.asymmetric t.toStrict

theorem anti_symmetric :
    Endorelation.AntiSymmetric ((· > ·) : {x : ℝ // -1 ≤ x ∧ x ≤ 1} → {x : ℝ // -1 ≤ x ∧ x ≤ 1} → Prop) :=
  Relations.Strict.anti_symmetric t.toStrict

theorem anti_asymmetric :
    Endorelation.AntiAsymmetric ((· > ·) : {x : ℝ // -1 ≤ x ∧ x ≤ 1} → {x : ℝ // -1 ≤ x ∧ x ≤ 1} → Prop) :=
  Relations.Strict.anti_asymmetric t.toStrict

theorem transitive :
    Endorelation.Transitive ((· > ·) : {x : ℝ // -1 ≤ x ∧ x ≤ 1} → {x : ℝ // -1 ≤ x ∧ x ≤ 1} → Prop) :=
  Relations.Strict.transitive t.toStrict

theorem anti_transitive :
    ¬ Endorelation.AntiTransitive ((· > ·) : {x : ℝ // -1 ≤ x ∧ x ≤ 1} → {x : ℝ // -1 ≤ x ∧ x ≤ 1} → Prop) :=
  Relations.Chain.not_anti_transitive c

theorem quasi_transitive :
    Endorelation.QuasiTransitive ((· > ·) : {x : ℝ // -1 ≤ x ∧ x ≤ 1} → {x : ℝ // -1 ≤ x ∧ x ≤ 1} → Prop) :=
  Relations.Strict.quasi_transitive t.toStrict

theorem well_founded :
    ¬ Endorelation.WellFounded ((· > ·) : {x : ℝ // -1 ≤ x ∧ x ≤ 1} → {x : ℝ // -1 ≤ x ∧ x ≤ 1} → Prop) :=
  drop.elim (Relations.not_well_founded (R := fun a b => b < a))

theorem left_total :
    ¬ Endorelation.LeftTotal ((· > ·) : {x : ℝ // -1 ≤ x ∧ x ≤ 1} → {x : ℝ // -1 ≤ x ∧ x ≤ 1} → Prop) :=
  Relations.not_left_total top

theorem left_total_except :
    Endorelation.Except.LeftTotal ((· > ·) : {x : ℝ // -1 ≤ x ∧ x ≤ 1} → {x : ℝ // -1 ≤ x ∧ x ≤ 1} → Prop) ⟨-1, le_rfl, by norm_num⟩ :=
  t.left_total_except top

theorem right_total :
    ¬ Endorelation.RightTotal ((· > ·) : {x : ℝ // -1 ≤ x ∧ x ≤ 1} → {x : ℝ // -1 ≤ x ∧ x ≤ 1} → Prop) :=
  Relations.not_right_total bottom

theorem right_total_except :
    Endorelation.Except.RightTotal ((· > ·) : {x : ℝ // -1 ≤ x ∧ x ≤ 1} → {x : ℝ // -1 ≤ x ∧ x ≤ 1} → Prop) ⟨1, by norm_num, le_rfl⟩ :=
  t.right_total_except bottom

theorem left_unique :
    ¬ Endorelation.LeftUnique ((· > ·) : {x : ℝ // -1 ≤ x ∧ x ≤ 1} → {x : ℝ // -1 ≤ x ∧ x ≤ 1} → Prop) :=
  Relations.Chain.not_left_unique c

theorem right_unique :
    ¬ Endorelation.RightUnique ((· > ·) : {x : ℝ // -1 ≤ x ∧ x ≤ 1} → {x : ℝ // -1 ≤ x ∧ x ≤ 1} → Prop) :=
  Relations.Chain.not_right_unique c

theorem left_euclidean :
    ¬ Endorelation.LeftEuclidean ((· > ·) : {x : ℝ // -1 ≤ x ∧ x ≤ 1} → {x : ℝ // -1 ≤ x ∧ x ≤ 1} → Prop) :=
  Relations.Pair.not_left_euclidean c.toPair

theorem right_euclidean :
    ¬ Endorelation.RightEuclidean ((· > ·) : {x : ℝ // -1 ≤ x ∧ x ≤ 1} → {x : ℝ // -1 ≤ x ∧ x ≤ 1} → Prop) :=
  Relations.Pair.not_right_euclidean c.toPair

theorem difunctional :
    ¬ Endorelation.Difunctional ((· > ·) : {x : ℝ // -1 ≤ x ∧ x ≤ 1} → {x : ℝ // -1 ≤ x ∧ x ≤ 1} → Prop) :=
  Relations.Chain.not_difunctional c

theorem dense :
    Endorelation.Dense ((· > ·) : {x : ℝ // -1 ≤ x ∧ x ≤ 1} → {x : ℝ // -1 ≤ x ∧ x ≤ 1} → Prop) :=
  between

theorem comparable :
    ¬ Endorelation.Comparable ((· > ·) : {x : ℝ // -1 ≤ x ∧ x ≤ 1} → {x : ℝ // -1 ≤ x ∧ x ≤ 1} → Prop) :=
  Relations.Strict.not_comparable t.toStrict

theorem incomparable :
    ¬ Endorelation.Incomparable ((· > ·) : {x : ℝ // -1 ≤ x ∧ x ≤ 1} → {x : ℝ // -1 ≤ x ∧ x ≤ 1} → Prop) :=
  Relations.Pair.not_incomparable c.toPair

theorem has_increasing_pair :
    ¬ Endorelation.HasIncreasingPair ((· > ·) : {x : ℝ // -1 ≤ x ∧ x ≤ 1} → {x : ℝ // -1 ≤ x ∧ x ≤ 1} → Prop) :=
  Relations.Strict.not_has_increasing_pair t.toStrict

theorem has_least :
    ¬ Endorelation.HasLeast ((· > ·) : {x : ℝ // -1 ≤ x ∧ x ≤ 1} → {x : ℝ // -1 ≤ x ∧ x ≤ 1} → Prop) :=
  Relations.Strict.not_has_least t.toStrict

theorem has_least_except :
    Endorelation.Except.HasLeast ((· > ·) : {x : ℝ // -1 ≤ x ∧ x ≤ 1} → {x : ℝ // -1 ≤ x ∧ x ≤ 1} → Prop) ⟨1, by norm_num, le_rfl⟩ :=
  t.has_least_except bottom

theorem has_greatest :
    ¬ Endorelation.HasGreatest ((· > ·) : {x : ℝ // -1 ≤ x ∧ x ≤ 1} → {x : ℝ // -1 ≤ x ∧ x ≤ 1} → Prop) :=
  Relations.Strict.not_has_greatest t.toStrict

theorem has_greatest_except :
    Endorelation.Except.HasGreatest ((· > ·) : {x : ℝ // -1 ≤ x ∧ x ≤ 1} → {x : ℝ // -1 ≤ x ∧ x ≤ 1} → Prop) ⟨-1, le_rfl, by norm_num⟩ :=
  t.has_greatest_except top

theorem subsets_have_least :
    ¬ Endorelation.SubsetsHaveLeast ((· > ·) : {x : ℝ // -1 ≤ x ∧ x ≤ 1} → {x : ℝ // -1 ≤ x ∧ x ≤ 1} → Prop) :=
  Relations.Strict.not_subsets_have_least t.toStrict

theorem cotransitive :
    Endorelation.Cotransitive ((· > ·) : {x : ℝ // -1 ≤ x ∧ x ≤ 1} → {x : ℝ // -1 ≤ x ∧ x ≤ 1} → Prop) :=
  Relations.Total.cotransitive t

theorem complete :
    Endorelation.Complete ((· > ·) : {x : ℝ // -1 ≤ x ∧ x ≤ 1} → {x : ℝ // -1 ≤ x ∧ x ≤ 1} → Prop) :=
  Relations.Total.complete t

theorem transitivity_of_incomparability :
    Endorelation.TransitivityOfIncomparability ((· > ·) : {x : ℝ // -1 ≤ x ∧ x ≤ 1} → {x : ℝ // -1 ≤ x ∧ x ≤ 1} → Prop) :=
  Relations.Total.transitivity_of_incomparability t

theorem trichotomous :
    Endorelation.Trichotomous ((· > ·) : {x : ℝ // -1 ≤ x ∧ x ≤ 1} → {x : ℝ // -1 ≤ x ∧ x ≤ 1} → Prop) :=
  Relations.Total.trichotomous t

theorem ferrers :
    Endorelation.Ferrers ((· > ·) : {x : ℝ // -1 ≤ x ∧ x ≤ 1} → {x : ℝ // -1 ≤ x ∧ x ≤ 1} → Prop) :=
  Relations.Total.ferrers t

theorem semitransitive :
    Endorelation.Semitransitive ((· > ·) : {x : ℝ // -1 ≤ x ∧ x ≤ 1} → {x : ℝ // -1 ≤ x ∧ x ≤ 1} → Prop) :=
  Relations.Total.semitransitive t

theorem upward_directed :
    ¬ Endorelation.UpwardDirected ((· > ·) : {x : ℝ // -1 ≤ x ∧ x ≤ 1} → {x : ℝ // -1 ≤ x ∧ x ≤ 1} → Prop) :=
  Relations.not_upward_directed top

theorem upward_directed_except :
    Endorelation.Except.UpwardDirected ((· > ·) : {x : ℝ // -1 ≤ x ∧ x ≤ 1} → {x : ℝ // -1 ≤ x ∧ x ≤ 1} → Prop) ⟨-1, le_rfl, by norm_num⟩ :=
  t.upward_directed_except top

theorem downward_directed :
    ¬ Endorelation.DownwardDirected ((· > ·) : {x : ℝ // -1 ≤ x ∧ x ≤ 1} → {x : ℝ // -1 ≤ x ∧ x ≤ 1} → Prop) :=
  Relations.not_downward_directed bottom

theorem downward_directed_except :
    Endorelation.Except.DownwardDirected ((· > ·) : {x : ℝ // -1 ≤ x ∧ x ≤ 1} → {x : ℝ // -1 ≤ x ∧ x ≤ 1} → Prop) ⟨1, by norm_num, le_rfl⟩ :=
  t.downward_directed_except bottom

theorem set_like :
    Endorelation.SetLike ((· > ·) : {x : ℝ // -1 ≤ x ∧ x ≤ 1} → {x : ℝ // -1 ≤ x ∧ x ≤ 1} → Prop) :=
  Endorelation.setLike _

theorem rigid :
    ¬ Endorelation.Rigid ((· > ·) : {x : ℝ // -1 ≤ x ∧ x ≤ 1} → {x : ℝ // -1 ≤ x ∧ x ≤ 1} → Prop) :=
  RelationMoves.closed.conv.not_rigid

end endorelation.interval_11.gt
