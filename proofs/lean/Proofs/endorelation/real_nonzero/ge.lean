import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Odbas.Between
import Odbas.Complete
import Odbas.Moves
import Odbas.PartOrders
import Odbas.RelationMoves

/-! (ℝ*, ≥) -/

namespace endorelation.real_nonzero.ge
open Odbas

private theorem t : Relations.Total (fun a b : ℝˣ => b < a) := PartOrders.nonzero.toTotal.flip
private theorem c : Relations.Chain (fun a b : ℝˣ => b < a) := PartOrders.nonzero.toChain.flip
private theorem up : ∀ a : ℝˣ, ∃ b, b < a := PartOrders.nonzero.down
private theorem down : ∀ a : ℝˣ, ∃ b, a < b := PartOrders.nonzero.up
private theorem between : ∀ a b : ℝˣ, b < a → ∃ x, x < a ∧ b < x := fun _ _ h =>
  (PartOrders.nonzero.between h).imp fun _ => And.symm
private theorem drop : ∃ x : ℕ → ℝˣ, ∀ i, (x i) < (x (i + 1)) := c.toPair.descent between
private theorem le (a b : ℝˣ) : b ≤ a ↔ b < a ∨ a = b := (Relations.le_iff b a).trans (or_congr Iff.rfl eq_comm)

theorem universal : ¬ Endorelation.Universal ((· ≥ ·) : ℝˣ → ℝˣ → Prop) :=
  Relations.Pair.Weak.not_universal le c.toPair

theorem empty : ¬ Endorelation.Empty ((· ≥ ·) : ℝˣ → ℝˣ → Prop) :=
  Relations.Strict.Weak.not_empty le t.toStrict

theorem identity : ¬ Endorelation.Identity ((· ≥ ·) : ℝˣ → ℝˣ → Prop) :=
  Relations.Pair.Weak.not_identity le c.toPair

theorem anti_identity : ¬ Endorelation.AntiIdentity ((· ≥ ·) : ℝˣ → ℝˣ → Prop) :=
  Relations.Strict.Weak.not_anti_identity le t.toStrict

theorem reflexive : Endorelation.Reflexive ((· ≥ ·) : ℝˣ → ℝˣ → Prop) :=
  Relations.Strict.Weak.reflexive le t.toStrict

theorem anti_reflexive : ¬ Endorelation.AntiReflexive ((· ≥ ·) : ℝˣ → ℝˣ → Prop) :=
  Relations.Strict.Weak.not_anti_reflexive le t.toStrict

theorem coreflexive : ¬ Endorelation.Coreflexive ((· ≥ ·) : ℝˣ → ℝˣ → Prop) :=
  Relations.Pair.Weak.not_coreflexive le c.toPair

theorem anti_coreflexive : ¬ Endorelation.AntiCoreflexive ((· ≥ ·) : ℝˣ → ℝˣ → Prop) :=
  Relations.Strict.Weak.not_anti_coreflexive le t.toStrict

theorem left_quasi_reflexive : Endorelation.LeftQuasiReflexive ((· ≥ ·) : ℝˣ → ℝˣ → Prop) :=
  Relations.Strict.Weak.left_quasi_reflexive le t.toStrict

theorem right_quasi_reflexive : Endorelation.RightQuasiReflexive ((· ≥ ·) : ℝˣ → ℝˣ → Prop) :=
  Relations.Strict.Weak.right_quasi_reflexive le t.toStrict

theorem symmetric : ¬ Endorelation.Symmetric ((· ≥ ·) : ℝˣ → ℝˣ → Prop) :=
  Relations.Pair.Weak.not_symmetric le c.toPair

theorem asymmetric : ¬ Endorelation.Asymmetric ((· ≥ ·) : ℝˣ → ℝˣ → Prop) :=
  Relations.Strict.Weak.not_asymmetric le t.toStrict

theorem anti_symmetric : Endorelation.AntiSymmetric ((· ≥ ·) : ℝˣ → ℝˣ → Prop) :=
  Relations.Strict.Weak.anti_symmetric le t.toStrict

theorem anti_asymmetric : ¬ Endorelation.AntiAsymmetric ((· ≥ ·) : ℝˣ → ℝˣ → Prop) :=
  Relations.Strict.Weak.not_anti_asymmetric le t.toStrict

theorem transitive : Endorelation.Transitive ((· ≥ ·) : ℝˣ → ℝˣ → Prop) :=
  Relations.Strict.Weak.transitive le t.toStrict

theorem anti_transitive : ¬ Endorelation.AntiTransitive ((· ≥ ·) : ℝˣ → ℝˣ → Prop) :=
  Relations.Strict.Weak.not_anti_transitive le t.toStrict

theorem quasi_transitive : Endorelation.QuasiTransitive ((· ≥ ·) : ℝˣ → ℝˣ → Prop) :=
  Relations.Strict.Weak.quasi_transitive le t.toStrict

theorem well_founded : ¬ Endorelation.WellFounded ((· ≥ ·) : ℝˣ → ℝˣ → Prop) :=
  Relations.Strict.Weak.not_well_founded le t.toStrict

theorem left_total : Endorelation.LeftTotal ((· ≥ ·) : ℝˣ → ℝˣ → Prop) :=
  Relations.Strict.Weak.left_total le t.toStrict

theorem right_total : Endorelation.RightTotal ((· ≥ ·) : ℝˣ → ℝˣ → Prop) :=
  Relations.Strict.Weak.right_total le t.toStrict

theorem left_unique : ¬ Endorelation.LeftUnique ((· ≥ ·) : ℝˣ → ℝˣ → Prop) :=
  Relations.Pair.Weak.not_left_unique le c.toPair

theorem right_unique : ¬ Endorelation.RightUnique ((· ≥ ·) : ℝˣ → ℝˣ → Prop) :=
  Relations.Pair.Weak.not_right_unique le c.toPair

theorem left_euclidean : ¬ Endorelation.LeftEuclidean ((· ≥ ·) : ℝˣ → ℝˣ → Prop) :=
  Relations.Pair.Weak.not_left_euclidean le c.toPair

theorem right_euclidean : ¬ Endorelation.RightEuclidean ((· ≥ ·) : ℝˣ → ℝˣ → Prop) :=
  Relations.Pair.Weak.not_right_euclidean le c.toPair

theorem difunctional : ¬ Endorelation.Difunctional ((· ≥ ·) : ℝˣ → ℝˣ → Prop) :=
  Relations.Pair.Weak.not_difunctional le c.toPair

theorem dense : Endorelation.Dense ((· ≥ ·) : ℝˣ → ℝˣ → Prop) :=
  Relations.Strict.Weak.dense le t.toStrict

theorem comparable : Endorelation.Comparable ((· ≥ ·) : ℝˣ → ℝˣ → Prop) :=
  Relations.Total.Weak.comparable le t

theorem incomparable : ¬ Endorelation.Incomparable ((· ≥ ·) : ℝˣ → ℝˣ → Prop) :=
  Relations.Strict.Weak.not_incomparable le t.toStrict

theorem has_increasing_pair : ¬ Endorelation.HasIncreasingPair ((· ≥ ·) : ℝˣ → ℝˣ → Prop) :=
  drop.elim (Relations.not_has_increasing_pair le t.toStrict)

theorem has_least : ¬ Endorelation.HasLeast ((· ≥ ·) : ℝˣ → ℝˣ → Prop) :=
  Relations.not_has_least le t.toStrict down

theorem has_greatest : ¬ Endorelation.HasGreatest ((· ≥ ·) : ℝˣ → ℝˣ → Prop) :=
  Relations.not_has_greatest le t.toStrict up

theorem subsets_have_least : ¬ Endorelation.SubsetsHaveLeast ((· ≥ ·) : ℝˣ → ℝˣ → Prop) :=
  drop.elim (Relations.not_subsets_have_least le t.toStrict)

theorem trichotomous : ¬ Endorelation.Trichotomous ((· ≥ ·) : ℝˣ → ℝˣ → Prop) :=
  Relations.Strict.Weak.not_trichotomous le t.toStrict

theorem set_like : Endorelation.SetLike ((· ≥ ·) : ℝˣ → ℝˣ → Prop) := Endorelation.setLike _

theorem locally_finite : ¬ Endorelation.LocallyFinite ((· ≥ ·) : ℝˣ → ℝˣ → Prop) :=
  Between.conv (Between.not_units (K := ℝ))

theorem homogeneous : ¬ Endorelation.Homogeneous ((· ≥ ·) : ℝˣ → ℝˣ → Prop) :=
  fun h => Moves.real_nonzero (Moves.conv h)

theorem dedekind_complete : ¬ Endorelation.DedekindComplete ((· ≥ ·) : ℝˣ → ℝˣ → Prop) :=
  Complete.not_real_nonzero_ge

theorem rigid : ¬ Endorelation.Rigid ((· ≥ ·) : ℝˣ → ℝˣ → Prop) :=
  (RelationMoves.units.weak (W := (· ≤ ·)) fun _ _ => le_iff_lt_or_eq).conv.not_rigid

end endorelation.real_nonzero.ge
