import Mathlib.Algebra.Order.Ring.Rat
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Odbas.Between
import Odbas.Complete
import Odbas.Moves
import Odbas.PartOrders

/-! (ℚ*, ≤) -/

namespace endorelation.rat_nonzero.le
open Odbas

private theorem t : Relations.Total (· < · : ℚˣ → ℚˣ → Prop) := PartOrders.nonzero.toTotal
private theorem c : Relations.Chain (· < · : ℚˣ → ℚˣ → Prop) := PartOrders.nonzero.toChain
private theorem up : ∀ a : ℚˣ, ∃ b, a < b := PartOrders.nonzero.up
private theorem down : ∀ a : ℚˣ, ∃ b, b < a := PartOrders.nonzero.down
private theorem between : ∀ a b : ℚˣ, a < b → ∃ x, a < x ∧ x < b := fun _ _ => PartOrders.nonzero.between
private theorem drop : ∃ x : ℕ → ℚˣ, ∀ i, (x (i + 1)) < (x i) := c.toPair.descent between
private theorem le (a b : ℚˣ) : a ≤ b ↔ a < b ∨ a = b := Relations.le_iff a b

theorem universal : ¬ Endorelation.Universal ((· ≤ ·) : ℚˣ → ℚˣ → Prop) :=
  Relations.Pair.Weak.not_universal le c.toPair

theorem empty : ¬ Endorelation.Empty ((· ≤ ·) : ℚˣ → ℚˣ → Prop) :=
  Relations.Strict.Weak.not_empty le t.toStrict

theorem identity : ¬ Endorelation.Identity ((· ≤ ·) : ℚˣ → ℚˣ → Prop) :=
  Relations.Pair.Weak.not_identity le c.toPair

theorem anti_identity : ¬ Endorelation.AntiIdentity ((· ≤ ·) : ℚˣ → ℚˣ → Prop) :=
  Relations.Strict.Weak.not_anti_identity le t.toStrict

theorem reflexive : Endorelation.Reflexive ((· ≤ ·) : ℚˣ → ℚˣ → Prop) :=
  Relations.Strict.Weak.reflexive le t.toStrict

theorem anti_reflexive : ¬ Endorelation.AntiReflexive ((· ≤ ·) : ℚˣ → ℚˣ → Prop) :=
  Relations.Strict.Weak.not_anti_reflexive le t.toStrict

theorem coreflexive : ¬ Endorelation.Coreflexive ((· ≤ ·) : ℚˣ → ℚˣ → Prop) :=
  Relations.Pair.Weak.not_coreflexive le c.toPair

theorem anti_coreflexive : ¬ Endorelation.AntiCoreflexive ((· ≤ ·) : ℚˣ → ℚˣ → Prop) :=
  Relations.Strict.Weak.not_anti_coreflexive le t.toStrict

theorem left_quasi_reflexive : Endorelation.LeftQuasiReflexive ((· ≤ ·) : ℚˣ → ℚˣ → Prop) :=
  Relations.Strict.Weak.left_quasi_reflexive le t.toStrict

theorem right_quasi_reflexive : Endorelation.RightQuasiReflexive ((· ≤ ·) : ℚˣ → ℚˣ → Prop) :=
  Relations.Strict.Weak.right_quasi_reflexive le t.toStrict

theorem symmetric : ¬ Endorelation.Symmetric ((· ≤ ·) : ℚˣ → ℚˣ → Prop) :=
  Relations.Pair.Weak.not_symmetric le c.toPair

theorem asymmetric : ¬ Endorelation.Asymmetric ((· ≤ ·) : ℚˣ → ℚˣ → Prop) :=
  Relations.Strict.Weak.not_asymmetric le t.toStrict

theorem anti_symmetric : Endorelation.AntiSymmetric ((· ≤ ·) : ℚˣ → ℚˣ → Prop) :=
  Relations.Strict.Weak.anti_symmetric le t.toStrict

theorem anti_asymmetric : ¬ Endorelation.AntiAsymmetric ((· ≤ ·) : ℚˣ → ℚˣ → Prop) :=
  Relations.Strict.Weak.not_anti_asymmetric le t.toStrict

theorem transitive : Endorelation.Transitive ((· ≤ ·) : ℚˣ → ℚˣ → Prop) :=
  Relations.Strict.Weak.transitive le t.toStrict

theorem anti_transitive : ¬ Endorelation.AntiTransitive ((· ≤ ·) : ℚˣ → ℚˣ → Prop) :=
  Relations.Strict.Weak.not_anti_transitive le t.toStrict

theorem quasi_transitive : Endorelation.QuasiTransitive ((· ≤ ·) : ℚˣ → ℚˣ → Prop) :=
  Relations.Strict.Weak.quasi_transitive le t.toStrict

theorem well_founded : ¬ Endorelation.WellFounded ((· ≤ ·) : ℚˣ → ℚˣ → Prop) :=
  Relations.Strict.Weak.not_well_founded le t.toStrict

theorem left_total : Endorelation.LeftTotal ((· ≤ ·) : ℚˣ → ℚˣ → Prop) :=
  Relations.Strict.Weak.left_total le t.toStrict

theorem right_total : Endorelation.RightTotal ((· ≤ ·) : ℚˣ → ℚˣ → Prop) :=
  Relations.Strict.Weak.right_total le t.toStrict

theorem left_unique : ¬ Endorelation.LeftUnique ((· ≤ ·) : ℚˣ → ℚˣ → Prop) :=
  Relations.Pair.Weak.not_left_unique le c.toPair

theorem right_unique : ¬ Endorelation.RightUnique ((· ≤ ·) : ℚˣ → ℚˣ → Prop) :=
  Relations.Pair.Weak.not_right_unique le c.toPair

theorem left_euclidean : ¬ Endorelation.LeftEuclidean ((· ≤ ·) : ℚˣ → ℚˣ → Prop) :=
  Relations.Pair.Weak.not_left_euclidean le c.toPair

theorem right_euclidean : ¬ Endorelation.RightEuclidean ((· ≤ ·) : ℚˣ → ℚˣ → Prop) :=
  Relations.Pair.Weak.not_right_euclidean le c.toPair

theorem difunctional : ¬ Endorelation.Difunctional ((· ≤ ·) : ℚˣ → ℚˣ → Prop) :=
  Relations.Pair.Weak.not_difunctional le c.toPair

theorem dense : Endorelation.Dense ((· ≤ ·) : ℚˣ → ℚˣ → Prop) :=
  Relations.Strict.Weak.dense le t.toStrict

theorem comparable : Endorelation.Comparable ((· ≤ ·) : ℚˣ → ℚˣ → Prop) :=
  Relations.Total.Weak.comparable le t

theorem incomparable : ¬ Endorelation.Incomparable ((· ≤ ·) : ℚˣ → ℚˣ → Prop) :=
  Relations.Strict.Weak.not_incomparable le t.toStrict

theorem has_increasing_pair : ¬ Endorelation.HasIncreasingPair ((· ≤ ·) : ℚˣ → ℚˣ → Prop) :=
  drop.elim (Relations.not_has_increasing_pair le t.toStrict)

theorem has_least : ¬ Endorelation.HasLeast ((· ≤ ·) : ℚˣ → ℚˣ → Prop) :=
  Relations.not_has_least le t.toStrict down

theorem has_greatest : ¬ Endorelation.HasGreatest ((· ≤ ·) : ℚˣ → ℚˣ → Prop) :=
  Relations.not_has_greatest le t.toStrict up

theorem subsets_have_least : ¬ Endorelation.SubsetsHaveLeast ((· ≤ ·) : ℚˣ → ℚˣ → Prop) :=
  drop.elim (Relations.not_subsets_have_least le t.toStrict)

theorem trichotomous : ¬ Endorelation.Trichotomous ((· ≤ ·) : ℚˣ → ℚˣ → Prop) :=
  Relations.Strict.Weak.not_trichotomous le t.toStrict

theorem set_like : Endorelation.SetLike ((· ≤ ·) : ℚˣ → ℚˣ → Prop) := Endorelation.setLike _

theorem locally_finite : ¬ Endorelation.LocallyFinite ((· ≤ ·) : ℚˣ → ℚˣ → Prop) :=
  Between.not_units (K := ℚ)

theorem homogeneous : Endorelation.Homogeneous ((· ≤ ·) : ℚˣ → ℚˣ → Prop) :=
  Moves.even_rat_nonzero.le

theorem dedekind_complete : ¬ Endorelation.DedekindComplete ((· ≤ ·) : ℚˣ → ℚˣ → Prop) :=
  Complete.not_rat Units.val (fun r h => ⟨Units.mk0 r h.ne', rfl⟩) fun _ _ => Iff.rfl

end endorelation.rat_nonzero.le
