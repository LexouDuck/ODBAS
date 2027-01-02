import Mathlib.Algebra.CharZero.Infinite
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.Ring.Rat
import Odbas.Between
import Odbas.Complete
import Odbas.Moves
import Odbas.Relations

/-! (ℚ, ≥) -/

namespace endorelation.rat.ge
open Odbas

private theorem o' : Relations.Line (· < · : ℚ → ℚ → Prop) := Relations.line ℚ
private theorem o : Relations.Line (fun a b : ℚ => b < a) := o'.flip
private theorem le (a b : ℚ) : b ≤ a ↔ b < a ∨ a = b := (Relations.le_iff b a).trans (or_congr Iff.rfl eq_comm)

theorem universal : ¬ Endorelation.Universal ((· ≥ ·) : ℚ → ℚ → Prop) :=
  Relations.Pair.Weak.not_universal le o.toPair

theorem empty : ¬ Endorelation.Empty ((· ≥ ·) : ℚ → ℚ → Prop) :=
  Relations.Strict.Weak.not_empty le o.toStrict

theorem identity : ¬ Endorelation.Identity ((· ≥ ·) : ℚ → ℚ → Prop) :=
  Relations.Pair.Weak.not_identity le o.toPair

theorem anti_identity : ¬ Endorelation.AntiIdentity ((· ≥ ·) : ℚ → ℚ → Prop) :=
  Relations.Strict.Weak.not_anti_identity le o.toStrict

theorem reflexive : Endorelation.Reflexive ((· ≥ ·) : ℚ → ℚ → Prop) :=
  Relations.Strict.Weak.reflexive le o.toStrict

theorem anti_reflexive : ¬ Endorelation.AntiReflexive ((· ≥ ·) : ℚ → ℚ → Prop) :=
  Relations.Strict.Weak.not_anti_reflexive le o.toStrict

theorem coreflexive : ¬ Endorelation.Coreflexive ((· ≥ ·) : ℚ → ℚ → Prop) :=
  Relations.Pair.Weak.not_coreflexive le o.toPair

theorem anti_coreflexive : ¬ Endorelation.AntiCoreflexive ((· ≥ ·) : ℚ → ℚ → Prop) :=
  Relations.Strict.Weak.not_anti_coreflexive le o.toStrict

theorem left_quasi_reflexive : Endorelation.LeftQuasiReflexive ((· ≥ ·) : ℚ → ℚ → Prop) :=
  Relations.Strict.Weak.left_quasi_reflexive le o.toStrict

theorem right_quasi_reflexive : Endorelation.RightQuasiReflexive ((· ≥ ·) : ℚ → ℚ → Prop) :=
  Relations.Strict.Weak.right_quasi_reflexive le o.toStrict

theorem symmetric : ¬ Endorelation.Symmetric ((· ≥ ·) : ℚ → ℚ → Prop) :=
  Relations.Pair.Weak.not_symmetric le o.toPair

theorem asymmetric : ¬ Endorelation.Asymmetric ((· ≥ ·) : ℚ → ℚ → Prop) :=
  Relations.Strict.Weak.not_asymmetric le o.toStrict

theorem anti_symmetric : Endorelation.AntiSymmetric ((· ≥ ·) : ℚ → ℚ → Prop) :=
  Relations.Strict.Weak.anti_symmetric le o.toStrict

theorem anti_asymmetric : ¬ Endorelation.AntiAsymmetric ((· ≥ ·) : ℚ → ℚ → Prop) :=
  Relations.Strict.Weak.not_anti_asymmetric le o.toStrict

theorem transitive : Endorelation.Transitive ((· ≥ ·) : ℚ → ℚ → Prop) :=
  Relations.Strict.Weak.transitive le o.toStrict

theorem anti_transitive : ¬ Endorelation.AntiTransitive ((· ≥ ·) : ℚ → ℚ → Prop) :=
  Relations.Strict.Weak.not_anti_transitive le o.toStrict

theorem quasi_transitive : Endorelation.QuasiTransitive ((· ≥ ·) : ℚ → ℚ → Prop) :=
  Relations.Strict.Weak.quasi_transitive le o.toStrict

theorem well_founded : ¬ Endorelation.WellFounded ((· ≥ ·) : ℚ → ℚ → Prop) :=
  Relations.Strict.Weak.not_well_founded le o.toStrict

theorem left_total : Endorelation.LeftTotal ((· ≥ ·) : ℚ → ℚ → Prop) :=
  Relations.Strict.Weak.left_total le o.toStrict

theorem right_total : Endorelation.RightTotal ((· ≥ ·) : ℚ → ℚ → Prop) :=
  Relations.Strict.Weak.right_total le o.toStrict

theorem left_unique : ¬ Endorelation.LeftUnique ((· ≥ ·) : ℚ → ℚ → Prop) :=
  Relations.Pair.Weak.not_left_unique le o.toPair

theorem right_unique : ¬ Endorelation.RightUnique ((· ≥ ·) : ℚ → ℚ → Prop) :=
  Relations.Pair.Weak.not_right_unique le o.toPair

theorem left_euclidean : ¬ Endorelation.LeftEuclidean ((· ≥ ·) : ℚ → ℚ → Prop) :=
  Relations.Pair.Weak.not_left_euclidean le o.toPair

theorem right_euclidean : ¬ Endorelation.RightEuclidean ((· ≥ ·) : ℚ → ℚ → Prop) :=
  Relations.Pair.Weak.not_right_euclidean le o.toPair

theorem difunctional : ¬ Endorelation.Difunctional ((· ≥ ·) : ℚ → ℚ → Prop) :=
  Relations.Pair.Weak.not_difunctional le o.toPair

theorem dense : Endorelation.Dense ((· ≥ ·) : ℚ → ℚ → Prop) :=
  Relations.Strict.Weak.dense le o.toStrict

theorem incomparable : ¬ Endorelation.Incomparable ((· ≥ ·) : ℚ → ℚ → Prop) :=
  Relations.Strict.Weak.not_incomparable le o.toStrict

theorem trichotomous : ¬ Endorelation.Trichotomous ((· ≥ ·) : ℚ → ℚ → Prop) :=
  Relations.Strict.Weak.not_trichotomous le o.toStrict

theorem has_increasing_pair : ¬ Endorelation.HasIncreasingPair ((· ≥ ·) : ℚ → ℚ → Prop) :=
  Relations.Open.Weak.not_has_increasing_pair le o.toOpen

theorem has_least : ¬ Endorelation.HasLeast ((· ≥ ·) : ℚ → ℚ → Prop) :=
  Relations.Open.Weak.not_has_least le o.toOpen

theorem has_greatest : ¬ Endorelation.HasGreatest ((· ≥ ·) : ℚ → ℚ → Prop) :=
  Relations.Open.Weak.not_has_greatest le o.toOpen

theorem subsets_have_least : ¬ Endorelation.SubsetsHaveLeast ((· ≥ ·) : ℚ → ℚ → Prop) :=
  Relations.Open.Weak.not_subsets_have_least le o.toOpen

theorem comparable : Endorelation.Comparable ((· ≥ ·) : ℚ → ℚ → Prop) :=
  Relations.Total.Weak.comparable le o.toTotal

theorem set_like : Endorelation.SetLike ((· ≥ ·) : ℚ → ℚ → Prop) := Endorelation.setLike _

theorem locally_finite : ¬ Endorelation.LocallyFinite ((· ≥ ·) : ℚ → ℚ → Prop) :=
  Between.not_ge (zero_lt_one : (0 : ℚ) < 1)

theorem homogeneous : Endorelation.Homogeneous ((· ≥ ·) : ℚ → ℚ → Prop) :=
  (Moves.even_group (S := ℚ)).ge

theorem dedekind_complete : ¬ Endorelation.DedekindComplete ((· ≥ ·) : ℚ → ℚ → Prop) :=
  Complete.not_rat_ge id (fun r _ => ⟨r, rfl⟩) fun _ _ => Iff.rfl

end endorelation.rat.ge
