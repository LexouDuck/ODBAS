import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Odbas.Between
import Odbas.Complete
import Odbas.Moves
import Odbas.PartOrders

/-! (]-1;1[, ≥) -/

namespace endorelation.interval_11_open.ge
open Odbas

private theorem t : Relations.Total (fun a b : {x : ℝ // -1 < x ∧ x < 1} => b < a) := ((PartOrders.open_interval (by norm_num)).toTotal).flip
private theorem c : Relations.Chain (fun a b : {x : ℝ // -1 < x ∧ x < 1} => b < a) := ((PartOrders.open_interval (by norm_num)).toChain).flip
private instance : Nonempty ({x : ℝ // -1 < x ∧ x < 1}) := c.some
private theorem up : ∀ a : {x : ℝ // -1 < x ∧ x < 1}, ∃ b, b < a := (PartOrders.open_interval (by norm_num)).down
private theorem down : ∀ a : {x : ℝ // -1 < x ∧ x < 1}, ∃ b, a < b := (PartOrders.open_interval (by norm_num)).up
private theorem between : ∀ a b : {x : ℝ // -1 < x ∧ x < 1}, b < a → ∃ x, x < a ∧ b < x := fun _ _ h =>
  ((PartOrders.open_interval (by norm_num)).between h).imp fun _ => And.symm
private theorem drop : ∃ x : ℕ → {x : ℝ // -1 < x ∧ x < 1}, ∀ i, (x i) < (x (i + 1)) := c.toPair.descent between
private theorem le (a b : {x : ℝ // -1 < x ∧ x < 1}) : b ≤ a ↔ b < a ∨ a = b := (Relations.le_iff b a).trans (or_congr Iff.rfl eq_comm)

theorem universal :
    ¬ Endorelation.Universal ((· ≥ ·) : {x : ℝ // -1 < x ∧ x < 1} → {x : ℝ // -1 < x ∧ x < 1} → Prop) :=
  Relations.Pair.Weak.not_universal le c.toPair

theorem empty :
    ¬ Endorelation.Empty ((· ≥ ·) : {x : ℝ // -1 < x ∧ x < 1} → {x : ℝ // -1 < x ∧ x < 1} → Prop) :=
  Relations.Strict.Weak.not_empty le t.toStrict

theorem identity :
    ¬ Endorelation.Identity ((· ≥ ·) : {x : ℝ // -1 < x ∧ x < 1} → {x : ℝ // -1 < x ∧ x < 1} → Prop) :=
  Relations.Pair.Weak.not_identity le c.toPair

theorem anti_identity :
    ¬ Endorelation.AntiIdentity ((· ≥ ·) : {x : ℝ // -1 < x ∧ x < 1} → {x : ℝ // -1 < x ∧ x < 1} → Prop) :=
  Relations.Strict.Weak.not_anti_identity le t.toStrict

theorem reflexive :
    Endorelation.Reflexive ((· ≥ ·) : {x : ℝ // -1 < x ∧ x < 1} → {x : ℝ // -1 < x ∧ x < 1} → Prop) :=
  Relations.Strict.Weak.reflexive le t.toStrict

theorem anti_reflexive :
    ¬ Endorelation.AntiReflexive ((· ≥ ·) : {x : ℝ // -1 < x ∧ x < 1} → {x : ℝ // -1 < x ∧ x < 1} → Prop) :=
  Relations.Strict.Weak.not_anti_reflexive le t.toStrict

theorem coreflexive :
    ¬ Endorelation.Coreflexive ((· ≥ ·) : {x : ℝ // -1 < x ∧ x < 1} → {x : ℝ // -1 < x ∧ x < 1} → Prop) :=
  Relations.Pair.Weak.not_coreflexive le c.toPair

theorem anti_coreflexive :
    ¬ Endorelation.AntiCoreflexive ((· ≥ ·) : {x : ℝ // -1 < x ∧ x < 1} → {x : ℝ // -1 < x ∧ x < 1} → Prop) :=
  Relations.Strict.Weak.not_anti_coreflexive le t.toStrict

theorem left_quasi_reflexive :
    Endorelation.LeftQuasiReflexive ((· ≥ ·) : {x : ℝ // -1 < x ∧ x < 1} → {x : ℝ // -1 < x ∧ x < 1} → Prop) :=
  Relations.Strict.Weak.left_quasi_reflexive le t.toStrict

theorem right_quasi_reflexive :
    Endorelation.RightQuasiReflexive ((· ≥ ·) : {x : ℝ // -1 < x ∧ x < 1} → {x : ℝ // -1 < x ∧ x < 1} → Prop) :=
  Relations.Strict.Weak.right_quasi_reflexive le t.toStrict

theorem symmetric :
    ¬ Endorelation.Symmetric ((· ≥ ·) : {x : ℝ // -1 < x ∧ x < 1} → {x : ℝ // -1 < x ∧ x < 1} → Prop) :=
  Relations.Pair.Weak.not_symmetric le c.toPair

theorem asymmetric :
    ¬ Endorelation.Asymmetric ((· ≥ ·) : {x : ℝ // -1 < x ∧ x < 1} → {x : ℝ // -1 < x ∧ x < 1} → Prop) :=
  Relations.Strict.Weak.not_asymmetric le t.toStrict

theorem anti_symmetric :
    Endorelation.AntiSymmetric ((· ≥ ·) : {x : ℝ // -1 < x ∧ x < 1} → {x : ℝ // -1 < x ∧ x < 1} → Prop) :=
  Relations.Strict.Weak.anti_symmetric le t.toStrict

theorem anti_asymmetric :
    ¬ Endorelation.AntiAsymmetric ((· ≥ ·) : {x : ℝ // -1 < x ∧ x < 1} → {x : ℝ // -1 < x ∧ x < 1} → Prop) :=
  Relations.Strict.Weak.not_anti_asymmetric le t.toStrict

theorem transitive :
    Endorelation.Transitive ((· ≥ ·) : {x : ℝ // -1 < x ∧ x < 1} → {x : ℝ // -1 < x ∧ x < 1} → Prop) :=
  Relations.Strict.Weak.transitive le t.toStrict

theorem anti_transitive :
    ¬ Endorelation.AntiTransitive ((· ≥ ·) : {x : ℝ // -1 < x ∧ x < 1} → {x : ℝ // -1 < x ∧ x < 1} → Prop) :=
  Relations.Strict.Weak.not_anti_transitive le t.toStrict

theorem quasi_transitive :
    Endorelation.QuasiTransitive ((· ≥ ·) : {x : ℝ // -1 < x ∧ x < 1} → {x : ℝ // -1 < x ∧ x < 1} → Prop) :=
  Relations.Strict.Weak.quasi_transitive le t.toStrict

theorem well_founded :
    ¬ Endorelation.WellFounded ((· ≥ ·) : {x : ℝ // -1 < x ∧ x < 1} → {x : ℝ // -1 < x ∧ x < 1} → Prop) :=
  Relations.Strict.Weak.not_well_founded le t.toStrict

theorem left_total :
    Endorelation.LeftTotal ((· ≥ ·) : {x : ℝ // -1 < x ∧ x < 1} → {x : ℝ // -1 < x ∧ x < 1} → Prop) :=
  Relations.Strict.Weak.left_total le t.toStrict

theorem right_total :
    Endorelation.RightTotal ((· ≥ ·) : {x : ℝ // -1 < x ∧ x < 1} → {x : ℝ // -1 < x ∧ x < 1} → Prop) :=
  Relations.Strict.Weak.right_total le t.toStrict

theorem left_unique :
    ¬ Endorelation.LeftUnique ((· ≥ ·) : {x : ℝ // -1 < x ∧ x < 1} → {x : ℝ // -1 < x ∧ x < 1} → Prop) :=
  Relations.Pair.Weak.not_left_unique le c.toPair

theorem right_unique :
    ¬ Endorelation.RightUnique ((· ≥ ·) : {x : ℝ // -1 < x ∧ x < 1} → {x : ℝ // -1 < x ∧ x < 1} → Prop) :=
  Relations.Pair.Weak.not_right_unique le c.toPair

theorem left_euclidean :
    ¬ Endorelation.LeftEuclidean ((· ≥ ·) : {x : ℝ // -1 < x ∧ x < 1} → {x : ℝ // -1 < x ∧ x < 1} → Prop) :=
  Relations.Pair.Weak.not_left_euclidean le c.toPair

theorem right_euclidean :
    ¬ Endorelation.RightEuclidean ((· ≥ ·) : {x : ℝ // -1 < x ∧ x < 1} → {x : ℝ // -1 < x ∧ x < 1} → Prop) :=
  Relations.Pair.Weak.not_right_euclidean le c.toPair

theorem difunctional :
    ¬ Endorelation.Difunctional ((· ≥ ·) : {x : ℝ // -1 < x ∧ x < 1} → {x : ℝ // -1 < x ∧ x < 1} → Prop) :=
  Relations.Pair.Weak.not_difunctional le c.toPair

theorem dense :
    Endorelation.Dense ((· ≥ ·) : {x : ℝ // -1 < x ∧ x < 1} → {x : ℝ // -1 < x ∧ x < 1} → Prop) :=
  Relations.Strict.Weak.dense le t.toStrict

theorem comparable :
    Endorelation.Comparable ((· ≥ ·) : {x : ℝ // -1 < x ∧ x < 1} → {x : ℝ // -1 < x ∧ x < 1} → Prop) :=
  Relations.Total.Weak.comparable le t

theorem incomparable :
    ¬ Endorelation.Incomparable ((· ≥ ·) : {x : ℝ // -1 < x ∧ x < 1} → {x : ℝ // -1 < x ∧ x < 1} → Prop) :=
  Relations.Strict.Weak.not_incomparable le t.toStrict

theorem has_increasing_pair :
    ¬ Endorelation.HasIncreasingPair ((· ≥ ·) : {x : ℝ // -1 < x ∧ x < 1} → {x : ℝ // -1 < x ∧ x < 1} → Prop) :=
  drop.elim (Relations.not_has_increasing_pair le t.toStrict)

theorem has_least :
    ¬ Endorelation.HasLeast ((· ≥ ·) : {x : ℝ // -1 < x ∧ x < 1} → {x : ℝ // -1 < x ∧ x < 1} → Prop) :=
  Relations.not_has_least le t.toStrict down

theorem has_greatest :
    ¬ Endorelation.HasGreatest ((· ≥ ·) : {x : ℝ // -1 < x ∧ x < 1} → {x : ℝ // -1 < x ∧ x < 1} → Prop) :=
  Relations.not_has_greatest le t.toStrict up

theorem subsets_have_least :
    ¬ Endorelation.SubsetsHaveLeast ((· ≥ ·) : {x : ℝ // -1 < x ∧ x < 1} → {x : ℝ // -1 < x ∧ x < 1} → Prop) :=
  drop.elim (Relations.not_subsets_have_least le t.toStrict)

theorem trichotomous :
    ¬ Endorelation.Trichotomous ((· ≥ ·) : {x : ℝ // -1 < x ∧ x < 1} → {x : ℝ // -1 < x ∧ x < 1} → Prop) :=
  Relations.Strict.Weak.not_trichotomous le t.toStrict

theorem set_like :
    Endorelation.SetLike ((· ≥ ·) : {x : ℝ // -1 < x ∧ x < 1} → {x : ℝ // -1 < x ∧ x < 1} → Prop) :=
  Endorelation.setLike _

theorem locally_finite :
    ¬ Endorelation.LocallyFinite ((· ≥ ·) : {x : ℝ // -1 < x ∧ x < 1} → {x : ℝ // -1 < x ∧ x < 1} → Prop) :=
  Between.conv (Between.not_part (K := ℝ) (p := fun x => -1 < x ∧ x < 1) (a := 1/4) (b := 1/2) (by norm_num) fun x _ _ => by constructor <;> linarith)

theorem homogeneous :
    Endorelation.Homogeneous ((· ≥ ·) : {x : ℝ // -1 < x ∧ x < 1} → {x : ℝ // -1 < x ∧ x < 1} → Prop) :=
  (Moves.even_open (K := ℝ)).ge

theorem dedekind_complete :
    Endorelation.DedekindComplete ((· ≥ ·) : {x : ℝ // -1 < x ∧ x < 1} → {x : ℝ // -1 < x ∧ x < 1} → Prop) :=
  Complete.real_ge fun _ _ _ ha hb h k => ⟨ha.1.trans_le h, k.trans_lt hb.2⟩

end endorelation.interval_11_open.ge
