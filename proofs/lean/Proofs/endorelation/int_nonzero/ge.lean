import Mathlib.Algebra.Order.Group.Int
import Mathlib.Data.Int.ConditionallyCompleteOrder
import Mathlib.Data.Int.Interval
import Odbas.Between
import Odbas.Complete
import Odbas.Moves
import Odbas.PartOrders

/-! (ℤ*, ≥) -/

namespace endorelation.int_nonzero.ge
open Odbas

private theorem t : Relations.Total (fun a b : {x : ℤ // x ≠ 0} => b < a) := (Relations.less _).flip
private theorem c : Relations.Chain (fun a b : {x : ℤ // x ≠ 0} => b < a) := PartOrders.int_row.flip
private instance : Nonempty ({x : ℤ // x ≠ 0}) := c.some
private theorem up : ∀ a : {x : ℤ // x ≠ 0}, ∃ b, b < a := PartOrders.int_down
private theorem down : ∀ a : {x : ℤ // x ≠ 0}, ∃ b, a < b := PartOrders.int_up
private theorem drop : ∃ x : ℕ → {x : ℤ // x ≠ 0}, ∀ i, (x i) < (x (i + 1)) := ⟨PartOrders.int_climb, PartOrders.int_climbs⟩
private theorem le (a b : {x : ℤ // x ≠ 0}) : b ≤ a ↔ b < a ∨ a = b := (Relations.le_iff b a).trans (or_congr Iff.rfl eq_comm)

theorem universal :
    ¬ Endorelation.Universal ((· ≥ ·) : {x : ℤ // x ≠ 0} → {x : ℤ // x ≠ 0} → Prop) :=
  Relations.Pair.Weak.not_universal le c.toPair

theorem empty : ¬ Endorelation.Empty ((· ≥ ·) : {x : ℤ // x ≠ 0} → {x : ℤ // x ≠ 0} → Prop) :=
  Relations.Strict.Weak.not_empty le t.toStrict

theorem identity :
    ¬ Endorelation.Identity ((· ≥ ·) : {x : ℤ // x ≠ 0} → {x : ℤ // x ≠ 0} → Prop) :=
  Relations.Pair.Weak.not_identity le c.toPair

theorem anti_identity :
    ¬ Endorelation.AntiIdentity ((· ≥ ·) : {x : ℤ // x ≠ 0} → {x : ℤ // x ≠ 0} → Prop) :=
  Relations.Strict.Weak.not_anti_identity le t.toStrict

theorem reflexive :
    Endorelation.Reflexive ((· ≥ ·) : {x : ℤ // x ≠ 0} → {x : ℤ // x ≠ 0} → Prop) :=
  Relations.Strict.Weak.reflexive le t.toStrict

theorem anti_reflexive :
    ¬ Endorelation.AntiReflexive ((· ≥ ·) : {x : ℤ // x ≠ 0} → {x : ℤ // x ≠ 0} → Prop) :=
  Relations.Strict.Weak.not_anti_reflexive le t.toStrict

theorem coreflexive :
    ¬ Endorelation.Coreflexive ((· ≥ ·) : {x : ℤ // x ≠ 0} → {x : ℤ // x ≠ 0} → Prop) :=
  Relations.Pair.Weak.not_coreflexive le c.toPair

theorem anti_coreflexive :
    ¬ Endorelation.AntiCoreflexive ((· ≥ ·) : {x : ℤ // x ≠ 0} → {x : ℤ // x ≠ 0} → Prop) :=
  Relations.Strict.Weak.not_anti_coreflexive le t.toStrict

theorem left_quasi_reflexive :
    Endorelation.LeftQuasiReflexive ((· ≥ ·) : {x : ℤ // x ≠ 0} → {x : ℤ // x ≠ 0} → Prop) :=
  Relations.Strict.Weak.left_quasi_reflexive le t.toStrict

theorem right_quasi_reflexive :
    Endorelation.RightQuasiReflexive ((· ≥ ·) : {x : ℤ // x ≠ 0} → {x : ℤ // x ≠ 0} → Prop) :=
  Relations.Strict.Weak.right_quasi_reflexive le t.toStrict

theorem symmetric :
    ¬ Endorelation.Symmetric ((· ≥ ·) : {x : ℤ // x ≠ 0} → {x : ℤ // x ≠ 0} → Prop) :=
  Relations.Pair.Weak.not_symmetric le c.toPair

theorem asymmetric :
    ¬ Endorelation.Asymmetric ((· ≥ ·) : {x : ℤ // x ≠ 0} → {x : ℤ // x ≠ 0} → Prop) :=
  Relations.Strict.Weak.not_asymmetric le t.toStrict

theorem anti_symmetric :
    Endorelation.AntiSymmetric ((· ≥ ·) : {x : ℤ // x ≠ 0} → {x : ℤ // x ≠ 0} → Prop) :=
  Relations.Strict.Weak.anti_symmetric le t.toStrict

theorem anti_asymmetric :
    ¬ Endorelation.AntiAsymmetric ((· ≥ ·) : {x : ℤ // x ≠ 0} → {x : ℤ // x ≠ 0} → Prop) :=
  Relations.Strict.Weak.not_anti_asymmetric le t.toStrict

theorem transitive :
    Endorelation.Transitive ((· ≥ ·) : {x : ℤ // x ≠ 0} → {x : ℤ // x ≠ 0} → Prop) :=
  Relations.Strict.Weak.transitive le t.toStrict

theorem anti_transitive :
    ¬ Endorelation.AntiTransitive ((· ≥ ·) : {x : ℤ // x ≠ 0} → {x : ℤ // x ≠ 0} → Prop) :=
  Relations.Strict.Weak.not_anti_transitive le t.toStrict

theorem quasi_transitive :
    Endorelation.QuasiTransitive ((· ≥ ·) : {x : ℤ // x ≠ 0} → {x : ℤ // x ≠ 0} → Prop) :=
  Relations.Strict.Weak.quasi_transitive le t.toStrict

theorem well_founded :
    ¬ Endorelation.WellFounded ((· ≥ ·) : {x : ℤ // x ≠ 0} → {x : ℤ // x ≠ 0} → Prop) :=
  Relations.Strict.Weak.not_well_founded le t.toStrict

theorem left_total :
    Endorelation.LeftTotal ((· ≥ ·) : {x : ℤ // x ≠ 0} → {x : ℤ // x ≠ 0} → Prop) :=
  Relations.Strict.Weak.left_total le t.toStrict

theorem right_total :
    Endorelation.RightTotal ((· ≥ ·) : {x : ℤ // x ≠ 0} → {x : ℤ // x ≠ 0} → Prop) :=
  Relations.Strict.Weak.right_total le t.toStrict

theorem left_unique :
    ¬ Endorelation.LeftUnique ((· ≥ ·) : {x : ℤ // x ≠ 0} → {x : ℤ // x ≠ 0} → Prop) :=
  Relations.Pair.Weak.not_left_unique le c.toPair

theorem right_unique :
    ¬ Endorelation.RightUnique ((· ≥ ·) : {x : ℤ // x ≠ 0} → {x : ℤ // x ≠ 0} → Prop) :=
  Relations.Pair.Weak.not_right_unique le c.toPair

theorem left_euclidean :
    ¬ Endorelation.LeftEuclidean ((· ≥ ·) : {x : ℤ // x ≠ 0} → {x : ℤ // x ≠ 0} → Prop) :=
  Relations.Pair.Weak.not_left_euclidean le c.toPair

theorem right_euclidean :
    ¬ Endorelation.RightEuclidean ((· ≥ ·) : {x : ℤ // x ≠ 0} → {x : ℤ // x ≠ 0} → Prop) :=
  Relations.Pair.Weak.not_right_euclidean le c.toPair

theorem difunctional :
    ¬ Endorelation.Difunctional ((· ≥ ·) : {x : ℤ // x ≠ 0} → {x : ℤ // x ≠ 0} → Prop) :=
  Relations.Pair.Weak.not_difunctional le c.toPair

theorem dense : Endorelation.Dense ((· ≥ ·) : {x : ℤ // x ≠ 0} → {x : ℤ // x ≠ 0} → Prop) :=
  Relations.Strict.Weak.dense le t.toStrict

theorem comparable :
    Endorelation.Comparable ((· ≥ ·) : {x : ℤ // x ≠ 0} → {x : ℤ // x ≠ 0} → Prop) :=
  Relations.Total.Weak.comparable le t

theorem incomparable :
    ¬ Endorelation.Incomparable ((· ≥ ·) : {x : ℤ // x ≠ 0} → {x : ℤ // x ≠ 0} → Prop) :=
  Relations.Strict.Weak.not_incomparable le t.toStrict

theorem has_increasing_pair :
    ¬ Endorelation.HasIncreasingPair ((· ≥ ·) : {x : ℤ // x ≠ 0} → {x : ℤ // x ≠ 0} → Prop) :=
  drop.elim (Relations.not_has_increasing_pair le t.toStrict)

theorem has_least :
    ¬ Endorelation.HasLeast ((· ≥ ·) : {x : ℤ // x ≠ 0} → {x : ℤ // x ≠ 0} → Prop) :=
  Relations.not_has_least le t.toStrict down

theorem has_greatest :
    ¬ Endorelation.HasGreatest ((· ≥ ·) : {x : ℤ // x ≠ 0} → {x : ℤ // x ≠ 0} → Prop) :=
  Relations.not_has_greatest le t.toStrict up

theorem subsets_have_least :
    ¬ Endorelation.SubsetsHaveLeast ((· ≥ ·) : {x : ℤ // x ≠ 0} → {x : ℤ // x ≠ 0} → Prop) :=
  drop.elim (Relations.not_subsets_have_least le t.toStrict)

theorem trichotomous :
    ¬ Endorelation.Trichotomous ((· ≥ ·) : {x : ℤ // x ≠ 0} → {x : ℤ // x ≠ 0} → Prop) :=
  Relations.Strict.Weak.not_trichotomous le t.toStrict

theorem set_like : Endorelation.SetLike ((· ≥ ·) : {x : ℤ // x ≠ 0} → {x : ℤ // x ≠ 0} → Prop) :=
  Endorelation.setLike _

theorem locally_finite :
    Endorelation.LocallyFinite ((· ≥ ·) : {x : ℤ // x ≠ 0} → {x : ℤ // x ≠ 0} → Prop) :=
  Between.part (S := ℤ) Between.ge _

theorem homogeneous :
    Endorelation.Homogeneous ((· ≥ ·) : {x : ℤ // x ≠ 0} → {x : ℤ // x ≠ 0} → Prop) :=
  (Moves.Even.rename Moves.int_nonzero Moves.even_group).ge

theorem dedekind_complete :
    Endorelation.DedekindComplete ((· ≥ ·) : {x : ℤ // x ≠ 0} → {x : ℤ // x ≠ 0} → Prop) :=
  Complete.rename Moves.int_nonzero Moves.int_nonzero.surjective (fun _ _ => Moves.int_nonzero.le_iff_le.symm) Complete.ge

end endorelation.int_nonzero.ge
