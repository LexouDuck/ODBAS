import Mathlib.Algebra.Order.Ring.Rat
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Odbas.Between
import Odbas.Complete
import Odbas.PartOrders
import Odbas.RelationMoves

/-! (ℚ⁺, ≥) -/

namespace endorelation.rat_nonneg.ge
open Odbas

private theorem t : Relations.Total (fun a b : {x : ℚ // 0 ≤ x} => b < a) := (Relations.less _).flip
private theorem c : Relations.Chain (fun a b : {x : ℚ // 0 ≤ x} => b < a) := PartOrders.nonneg_row.flip
private instance : Nonempty ({x : ℚ // 0 ≤ x}) := c.some
private theorem top : ∀ a : {x : ℚ // 0 ≤ x}, ¬ a < ⟨0, le_rfl⟩ := PartOrders.nonneg_bottom
private theorem down : ∀ a : {x : ℚ // 0 ≤ x}, ∃ b, a < b := PartOrders.nonneg_up
private theorem between : ∀ a b : {x : ℚ // 0 ≤ x}, b < a → ∃ x, x < a ∧ b < x := fun a b h =>
  (PartOrders.nonneg_middle b a h).imp fun _ => And.symm
private theorem drop : ∃ x : ℕ → {x : ℚ // 0 ≤ x}, ∀ i, (x i) < (x (i + 1)) := c.toPair.descent between
private theorem le (a b : {x : ℚ // 0 ≤ x}) : b ≤ a ↔ b < a ∨ a = b := (Relations.le_iff b a).trans (or_congr Iff.rfl eq_comm)

theorem universal :
    ¬ Endorelation.Universal ((· ≥ ·) : {x : ℚ // 0 ≤ x} → {x : ℚ // 0 ≤ x} → Prop) :=
  Relations.Pair.Weak.not_universal le c.toPair

theorem empty : ¬ Endorelation.Empty ((· ≥ ·) : {x : ℚ // 0 ≤ x} → {x : ℚ // 0 ≤ x} → Prop) :=
  Relations.Strict.Weak.not_empty le t.toStrict

theorem identity :
    ¬ Endorelation.Identity ((· ≥ ·) : {x : ℚ // 0 ≤ x} → {x : ℚ // 0 ≤ x} → Prop) :=
  Relations.Pair.Weak.not_identity le c.toPair

theorem anti_identity :
    ¬ Endorelation.AntiIdentity ((· ≥ ·) : {x : ℚ // 0 ≤ x} → {x : ℚ // 0 ≤ x} → Prop) :=
  Relations.Strict.Weak.not_anti_identity le t.toStrict

theorem reflexive :
    Endorelation.Reflexive ((· ≥ ·) : {x : ℚ // 0 ≤ x} → {x : ℚ // 0 ≤ x} → Prop) :=
  Relations.Strict.Weak.reflexive le t.toStrict

theorem anti_reflexive :
    ¬ Endorelation.AntiReflexive ((· ≥ ·) : {x : ℚ // 0 ≤ x} → {x : ℚ // 0 ≤ x} → Prop) :=
  Relations.Strict.Weak.not_anti_reflexive le t.toStrict

theorem coreflexive :
    ¬ Endorelation.Coreflexive ((· ≥ ·) : {x : ℚ // 0 ≤ x} → {x : ℚ // 0 ≤ x} → Prop) :=
  Relations.Pair.Weak.not_coreflexive le c.toPair

theorem anti_coreflexive :
    ¬ Endorelation.AntiCoreflexive ((· ≥ ·) : {x : ℚ // 0 ≤ x} → {x : ℚ // 0 ≤ x} → Prop) :=
  Relations.Strict.Weak.not_anti_coreflexive le t.toStrict

theorem left_quasi_reflexive :
    Endorelation.LeftQuasiReflexive ((· ≥ ·) : {x : ℚ // 0 ≤ x} → {x : ℚ // 0 ≤ x} → Prop) :=
  Relations.Strict.Weak.left_quasi_reflexive le t.toStrict

theorem right_quasi_reflexive :
    Endorelation.RightQuasiReflexive ((· ≥ ·) : {x : ℚ // 0 ≤ x} → {x : ℚ // 0 ≤ x} → Prop) :=
  Relations.Strict.Weak.right_quasi_reflexive le t.toStrict

theorem symmetric :
    ¬ Endorelation.Symmetric ((· ≥ ·) : {x : ℚ // 0 ≤ x} → {x : ℚ // 0 ≤ x} → Prop) :=
  Relations.Pair.Weak.not_symmetric le c.toPair

theorem asymmetric :
    ¬ Endorelation.Asymmetric ((· ≥ ·) : {x : ℚ // 0 ≤ x} → {x : ℚ // 0 ≤ x} → Prop) :=
  Relations.Strict.Weak.not_asymmetric le t.toStrict

theorem anti_symmetric :
    Endorelation.AntiSymmetric ((· ≥ ·) : {x : ℚ // 0 ≤ x} → {x : ℚ // 0 ≤ x} → Prop) :=
  Relations.Strict.Weak.anti_symmetric le t.toStrict

theorem anti_asymmetric :
    ¬ Endorelation.AntiAsymmetric ((· ≥ ·) : {x : ℚ // 0 ≤ x} → {x : ℚ // 0 ≤ x} → Prop) :=
  Relations.Strict.Weak.not_anti_asymmetric le t.toStrict

theorem transitive :
    Endorelation.Transitive ((· ≥ ·) : {x : ℚ // 0 ≤ x} → {x : ℚ // 0 ≤ x} → Prop) :=
  Relations.Strict.Weak.transitive le t.toStrict

theorem anti_transitive :
    ¬ Endorelation.AntiTransitive ((· ≥ ·) : {x : ℚ // 0 ≤ x} → {x : ℚ // 0 ≤ x} → Prop) :=
  Relations.Strict.Weak.not_anti_transitive le t.toStrict

theorem quasi_transitive :
    Endorelation.QuasiTransitive ((· ≥ ·) : {x : ℚ // 0 ≤ x} → {x : ℚ // 0 ≤ x} → Prop) :=
  Relations.Strict.Weak.quasi_transitive le t.toStrict

theorem well_founded :
    ¬ Endorelation.WellFounded ((· ≥ ·) : {x : ℚ // 0 ≤ x} → {x : ℚ // 0 ≤ x} → Prop) :=
  Relations.Strict.Weak.not_well_founded le t.toStrict

theorem left_total :
    Endorelation.LeftTotal ((· ≥ ·) : {x : ℚ // 0 ≤ x} → {x : ℚ // 0 ≤ x} → Prop) :=
  Relations.Strict.Weak.left_total le t.toStrict

theorem right_total :
    Endorelation.RightTotal ((· ≥ ·) : {x : ℚ // 0 ≤ x} → {x : ℚ // 0 ≤ x} → Prop) :=
  Relations.Strict.Weak.right_total le t.toStrict

theorem left_unique :
    ¬ Endorelation.LeftUnique ((· ≥ ·) : {x : ℚ // 0 ≤ x} → {x : ℚ // 0 ≤ x} → Prop) :=
  Relations.Pair.Weak.not_left_unique le c.toPair

theorem right_unique :
    ¬ Endorelation.RightUnique ((· ≥ ·) : {x : ℚ // 0 ≤ x} → {x : ℚ // 0 ≤ x} → Prop) :=
  Relations.Pair.Weak.not_right_unique le c.toPair

theorem left_euclidean :
    ¬ Endorelation.LeftEuclidean ((· ≥ ·) : {x : ℚ // 0 ≤ x} → {x : ℚ // 0 ≤ x} → Prop) :=
  Relations.Pair.Weak.not_left_euclidean le c.toPair

theorem right_euclidean :
    ¬ Endorelation.RightEuclidean ((· ≥ ·) : {x : ℚ // 0 ≤ x} → {x : ℚ // 0 ≤ x} → Prop) :=
  Relations.Pair.Weak.not_right_euclidean le c.toPair

theorem difunctional :
    ¬ Endorelation.Difunctional ((· ≥ ·) : {x : ℚ // 0 ≤ x} → {x : ℚ // 0 ≤ x} → Prop) :=
  Relations.Pair.Weak.not_difunctional le c.toPair

theorem dense : Endorelation.Dense ((· ≥ ·) : {x : ℚ // 0 ≤ x} → {x : ℚ // 0 ≤ x} → Prop) :=
  Relations.Strict.Weak.dense le t.toStrict

theorem comparable :
    Endorelation.Comparable ((· ≥ ·) : {x : ℚ // 0 ≤ x} → {x : ℚ // 0 ≤ x} → Prop) :=
  Relations.Total.Weak.comparable le t

theorem incomparable :
    ¬ Endorelation.Incomparable ((· ≥ ·) : {x : ℚ // 0 ≤ x} → {x : ℚ // 0 ≤ x} → Prop) :=
  Relations.Strict.Weak.not_incomparable le t.toStrict

theorem has_increasing_pair :
    ¬ Endorelation.HasIncreasingPair ((· ≥ ·) : {x : ℚ // 0 ≤ x} → {x : ℚ // 0 ≤ x} → Prop) :=
  drop.elim (Relations.not_has_increasing_pair le t.toStrict)

theorem has_least :
    ¬ Endorelation.HasLeast ((· ≥ ·) : {x : ℚ // 0 ≤ x} → {x : ℚ // 0 ≤ x} → Prop) :=
  Relations.not_has_least le t.toStrict down

theorem has_greatest :
    Endorelation.HasGreatest ((· ≥ ·) : {x : ℚ // 0 ≤ x} → {x : ℚ // 0 ≤ x} → Prop) :=
  Relations.has_greatest le fun _ => t.below top

theorem subsets_have_least :
    ¬ Endorelation.SubsetsHaveLeast ((· ≥ ·) : {x : ℚ // 0 ≤ x} → {x : ℚ // 0 ≤ x} → Prop) :=
  drop.elim (Relations.not_subsets_have_least le t.toStrict)

theorem trichotomous :
    ¬ Endorelation.Trichotomous ((· ≥ ·) : {x : ℚ // 0 ≤ x} → {x : ℚ // 0 ≤ x} → Prop) :=
  Relations.Strict.Weak.not_trichotomous le t.toStrict

theorem set_like : Endorelation.SetLike ((· ≥ ·) : {x : ℚ // 0 ≤ x} → {x : ℚ // 0 ≤ x} → Prop) :=
  Endorelation.setLike _

theorem locally_finite :
    ¬ Endorelation.LocallyFinite ((· ≥ ·) : {x : ℚ // 0 ≤ x} → {x : ℚ // 0 ≤ x} → Prop) :=
  Between.conv (Between.not_part (K := ℚ) (p := fun x => 0 ≤ x) (a := 1/4) (b := 1/2) (by norm_num) fun x _ _ => by linarith)

theorem dedekind_complete :
    ¬ Endorelation.DedekindComplete ((· ≥ ·) : {x : ℚ // 0 ≤ x} → {x : ℚ // 0 ≤ x} → Prop) :=
  Complete.not_rat_ge Subtype.val (fun r h => ⟨⟨r, h.le⟩, rfl⟩) fun _ _ => Iff.rfl

theorem rigid : ¬ Endorelation.Rigid ((· ≥ ·) : {x : ℚ // 0 ≤ x} → {x : ℚ // 0 ≤ x} → Prop) :=
  ((RelationMoves.nonneg (K := ℚ)).weak (W := (· ≤ ·)) fun _ _ => le_iff_lt_or_eq).conv.not_rigid

end endorelation.rat_nonneg.ge
