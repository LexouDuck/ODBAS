import Mathlib.Order.Interval.Finset.Nat
import Odbas.Between
import Odbas.Complete
import Odbas.PartOrders
import Odbas.RelationMoves

/-! (ℕ*, ≥) -/

namespace endorelation.nat_nonzero.ge
open Odbas

private theorem t : Relations.Total (fun a b : {x : ℕ // x ≠ 0} => b < a) := (Relations.less _).flip
private theorem c : Relations.Chain (fun a b : {x : ℕ // x ≠ 0} => b < a) := PartOrders.nat_row.flip
private instance : Nonempty ({x : ℕ // x ≠ 0}) := c.some
private theorem top : ∀ a : {x : ℕ // x ≠ 0}, ¬ a < ⟨1, by decide⟩ := PartOrders.nat_bottom
private theorem down : ∀ a : {x : ℕ // x ≠ 0}, ∃ b, a < b := PartOrders.nat_up
private theorem drop : ∃ x : ℕ → {x : ℕ // x ≠ 0}, ∀ i, (x i) < (x (i + 1)) := ⟨PartOrders.nat_climb, PartOrders.nat_climbs⟩
private theorem le (a b : {x : ℕ // x ≠ 0}) : b ≤ a ↔ b < a ∨ a = b := (Relations.le_iff b a).trans (or_congr Iff.rfl eq_comm)

theorem universal :
    ¬ Endorelation.Universal ((· ≥ ·) : {x : ℕ // x ≠ 0} → {x : ℕ // x ≠ 0} → Prop) :=
  Relations.Pair.Weak.not_universal le c.toPair

theorem empty : ¬ Endorelation.Empty ((· ≥ ·) : {x : ℕ // x ≠ 0} → {x : ℕ // x ≠ 0} → Prop) :=
  Relations.Strict.Weak.not_empty le t.toStrict

theorem identity :
    ¬ Endorelation.Identity ((· ≥ ·) : {x : ℕ // x ≠ 0} → {x : ℕ // x ≠ 0} → Prop) :=
  Relations.Pair.Weak.not_identity le c.toPair

theorem anti_identity :
    ¬ Endorelation.AntiIdentity ((· ≥ ·) : {x : ℕ // x ≠ 0} → {x : ℕ // x ≠ 0} → Prop) :=
  Relations.Strict.Weak.not_anti_identity le t.toStrict

theorem reflexive :
    Endorelation.Reflexive ((· ≥ ·) : {x : ℕ // x ≠ 0} → {x : ℕ // x ≠ 0} → Prop) :=
  Relations.Strict.Weak.reflexive le t.toStrict

theorem anti_reflexive :
    ¬ Endorelation.AntiReflexive ((· ≥ ·) : {x : ℕ // x ≠ 0} → {x : ℕ // x ≠ 0} → Prop) :=
  Relations.Strict.Weak.not_anti_reflexive le t.toStrict

theorem coreflexive :
    ¬ Endorelation.Coreflexive ((· ≥ ·) : {x : ℕ // x ≠ 0} → {x : ℕ // x ≠ 0} → Prop) :=
  Relations.Pair.Weak.not_coreflexive le c.toPair

theorem anti_coreflexive :
    ¬ Endorelation.AntiCoreflexive ((· ≥ ·) : {x : ℕ // x ≠ 0} → {x : ℕ // x ≠ 0} → Prop) :=
  Relations.Strict.Weak.not_anti_coreflexive le t.toStrict

theorem left_quasi_reflexive :
    Endorelation.LeftQuasiReflexive ((· ≥ ·) : {x : ℕ // x ≠ 0} → {x : ℕ // x ≠ 0} → Prop) :=
  Relations.Strict.Weak.left_quasi_reflexive le t.toStrict

theorem right_quasi_reflexive :
    Endorelation.RightQuasiReflexive ((· ≥ ·) : {x : ℕ // x ≠ 0} → {x : ℕ // x ≠ 0} → Prop) :=
  Relations.Strict.Weak.right_quasi_reflexive le t.toStrict

theorem symmetric :
    ¬ Endorelation.Symmetric ((· ≥ ·) : {x : ℕ // x ≠ 0} → {x : ℕ // x ≠ 0} → Prop) :=
  Relations.Pair.Weak.not_symmetric le c.toPair

theorem asymmetric :
    ¬ Endorelation.Asymmetric ((· ≥ ·) : {x : ℕ // x ≠ 0} → {x : ℕ // x ≠ 0} → Prop) :=
  Relations.Strict.Weak.not_asymmetric le t.toStrict

theorem anti_symmetric :
    Endorelation.AntiSymmetric ((· ≥ ·) : {x : ℕ // x ≠ 0} → {x : ℕ // x ≠ 0} → Prop) :=
  Relations.Strict.Weak.anti_symmetric le t.toStrict

theorem anti_asymmetric :
    ¬ Endorelation.AntiAsymmetric ((· ≥ ·) : {x : ℕ // x ≠ 0} → {x : ℕ // x ≠ 0} → Prop) :=
  Relations.Strict.Weak.not_anti_asymmetric le t.toStrict

theorem transitive :
    Endorelation.Transitive ((· ≥ ·) : {x : ℕ // x ≠ 0} → {x : ℕ // x ≠ 0} → Prop) :=
  Relations.Strict.Weak.transitive le t.toStrict

theorem anti_transitive :
    ¬ Endorelation.AntiTransitive ((· ≥ ·) : {x : ℕ // x ≠ 0} → {x : ℕ // x ≠ 0} → Prop) :=
  Relations.Strict.Weak.not_anti_transitive le t.toStrict

theorem quasi_transitive :
    Endorelation.QuasiTransitive ((· ≥ ·) : {x : ℕ // x ≠ 0} → {x : ℕ // x ≠ 0} → Prop) :=
  Relations.Strict.Weak.quasi_transitive le t.toStrict

theorem well_founded :
    ¬ Endorelation.WellFounded ((· ≥ ·) : {x : ℕ // x ≠ 0} → {x : ℕ // x ≠ 0} → Prop) :=
  Relations.Strict.Weak.not_well_founded le t.toStrict

theorem left_total :
    Endorelation.LeftTotal ((· ≥ ·) : {x : ℕ // x ≠ 0} → {x : ℕ // x ≠ 0} → Prop) :=
  Relations.Strict.Weak.left_total le t.toStrict

theorem right_total :
    Endorelation.RightTotal ((· ≥ ·) : {x : ℕ // x ≠ 0} → {x : ℕ // x ≠ 0} → Prop) :=
  Relations.Strict.Weak.right_total le t.toStrict

theorem left_unique :
    ¬ Endorelation.LeftUnique ((· ≥ ·) : {x : ℕ // x ≠ 0} → {x : ℕ // x ≠ 0} → Prop) :=
  Relations.Pair.Weak.not_left_unique le c.toPair

theorem right_unique :
    ¬ Endorelation.RightUnique ((· ≥ ·) : {x : ℕ // x ≠ 0} → {x : ℕ // x ≠ 0} → Prop) :=
  Relations.Pair.Weak.not_right_unique le c.toPair

theorem left_euclidean :
    ¬ Endorelation.LeftEuclidean ((· ≥ ·) : {x : ℕ // x ≠ 0} → {x : ℕ // x ≠ 0} → Prop) :=
  Relations.Pair.Weak.not_left_euclidean le c.toPair

theorem right_euclidean :
    ¬ Endorelation.RightEuclidean ((· ≥ ·) : {x : ℕ // x ≠ 0} → {x : ℕ // x ≠ 0} → Prop) :=
  Relations.Pair.Weak.not_right_euclidean le c.toPair

theorem difunctional :
    ¬ Endorelation.Difunctional ((· ≥ ·) : {x : ℕ // x ≠ 0} → {x : ℕ // x ≠ 0} → Prop) :=
  Relations.Pair.Weak.not_difunctional le c.toPair

theorem dense : Endorelation.Dense ((· ≥ ·) : {x : ℕ // x ≠ 0} → {x : ℕ // x ≠ 0} → Prop) :=
  Relations.Strict.Weak.dense le t.toStrict

theorem comparable :
    Endorelation.Comparable ((· ≥ ·) : {x : ℕ // x ≠ 0} → {x : ℕ // x ≠ 0} → Prop) :=
  Relations.Total.Weak.comparable le t

theorem incomparable :
    ¬ Endorelation.Incomparable ((· ≥ ·) : {x : ℕ // x ≠ 0} → {x : ℕ // x ≠ 0} → Prop) :=
  Relations.Strict.Weak.not_incomparable le t.toStrict

theorem has_increasing_pair :
    ¬ Endorelation.HasIncreasingPair ((· ≥ ·) : {x : ℕ // x ≠ 0} → {x : ℕ // x ≠ 0} → Prop) :=
  drop.elim (Relations.not_has_increasing_pair le t.toStrict)

theorem has_least :
    ¬ Endorelation.HasLeast ((· ≥ ·) : {x : ℕ // x ≠ 0} → {x : ℕ // x ≠ 0} → Prop) :=
  Relations.not_has_least le t.toStrict down

theorem has_greatest :
    Endorelation.HasGreatest ((· ≥ ·) : {x : ℕ // x ≠ 0} → {x : ℕ // x ≠ 0} → Prop) :=
  Relations.has_greatest le fun _ => t.below top

theorem subsets_have_least :
    ¬ Endorelation.SubsetsHaveLeast ((· ≥ ·) : {x : ℕ // x ≠ 0} → {x : ℕ // x ≠ 0} → Prop) :=
  drop.elim (Relations.not_subsets_have_least le t.toStrict)

theorem trichotomous :
    ¬ Endorelation.Trichotomous ((· ≥ ·) : {x : ℕ // x ≠ 0} → {x : ℕ // x ≠ 0} → Prop) :=
  Relations.Strict.Weak.not_trichotomous le t.toStrict

theorem set_like : Endorelation.SetLike ((· ≥ ·) : {x : ℕ // x ≠ 0} → {x : ℕ // x ≠ 0} → Prop) :=
  Endorelation.setLike _

theorem locally_finite :
    Endorelation.LocallyFinite ((· ≥ ·) : {x : ℕ // x ≠ 0} → {x : ℕ // x ≠ 0} → Prop) :=
  Between.part (S := ℕ) Between.ge _

theorem dedekind_complete :
    Endorelation.DedekindComplete ((· ≥ ·) : {x : ℕ // x ≠ 0} → {x : ℕ // x ≠ 0} → Prop) :=
  Complete.ge_of_least

theorem rigid : Endorelation.Rigid ((· ≥ ·) : {x : ℕ // x ≠ 0} → {x : ℕ // x ≠ 0} → Prop) :=
  fun f g ⟨p, q, r⟩ => Symmetries.well p q fun a b h => (r b a).mp h

end endorelation.nat_nonzero.ge
