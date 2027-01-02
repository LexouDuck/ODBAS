import Mathlib.Algebra.CharZero.Infinite
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Basic.Real.Basic
import Odbas.Between
import Odbas.Complete
import Odbas.Moves
import Odbas.Relations

/-! (ℝ, ≥) -/

namespace endorelation.real.ge
open Odbas

private theorem o' : Relations.Line (· < · : ℝ → ℝ → Prop) := Relations.line ℝ
private theorem o : Relations.Line (fun a b : ℝ => b < a) := o'.flip
private theorem le (a b : ℝ) : b ≤ a ↔ b < a ∨ a = b := (Relations.le_iff b a).trans (or_congr Iff.rfl eq_comm)

theorem universal : ¬ Endorelation.Universal ((· ≥ ·) : ℝ → ℝ → Prop) :=
  Relations.Pair.Weak.not_universal le o.toPair

theorem empty : ¬ Endorelation.Empty ((· ≥ ·) : ℝ → ℝ → Prop) :=
  Relations.Strict.Weak.not_empty le o.toStrict

theorem identity : ¬ Endorelation.Identity ((· ≥ ·) : ℝ → ℝ → Prop) :=
  Relations.Pair.Weak.not_identity le o.toPair

theorem anti_identity : ¬ Endorelation.AntiIdentity ((· ≥ ·) : ℝ → ℝ → Prop) :=
  Relations.Strict.Weak.not_anti_identity le o.toStrict

theorem reflexive : Endorelation.Reflexive ((· ≥ ·) : ℝ → ℝ → Prop) :=
  Relations.Strict.Weak.reflexive le o.toStrict

theorem anti_reflexive : ¬ Endorelation.AntiReflexive ((· ≥ ·) : ℝ → ℝ → Prop) :=
  Relations.Strict.Weak.not_anti_reflexive le o.toStrict

theorem coreflexive : ¬ Endorelation.Coreflexive ((· ≥ ·) : ℝ → ℝ → Prop) :=
  Relations.Pair.Weak.not_coreflexive le o.toPair

theorem anti_coreflexive : ¬ Endorelation.AntiCoreflexive ((· ≥ ·) : ℝ → ℝ → Prop) :=
  Relations.Strict.Weak.not_anti_coreflexive le o.toStrict

theorem left_quasi_reflexive : Endorelation.LeftQuasiReflexive ((· ≥ ·) : ℝ → ℝ → Prop) :=
  Relations.Strict.Weak.left_quasi_reflexive le o.toStrict

theorem right_quasi_reflexive : Endorelation.RightQuasiReflexive ((· ≥ ·) : ℝ → ℝ → Prop) :=
  Relations.Strict.Weak.right_quasi_reflexive le o.toStrict

theorem symmetric : ¬ Endorelation.Symmetric ((· ≥ ·) : ℝ → ℝ → Prop) :=
  Relations.Pair.Weak.not_symmetric le o.toPair

theorem asymmetric : ¬ Endorelation.Asymmetric ((· ≥ ·) : ℝ → ℝ → Prop) :=
  Relations.Strict.Weak.not_asymmetric le o.toStrict

theorem anti_symmetric : Endorelation.AntiSymmetric ((· ≥ ·) : ℝ → ℝ → Prop) :=
  Relations.Strict.Weak.anti_symmetric le o.toStrict

theorem anti_asymmetric : ¬ Endorelation.AntiAsymmetric ((· ≥ ·) : ℝ → ℝ → Prop) :=
  Relations.Strict.Weak.not_anti_asymmetric le o.toStrict

theorem transitive : Endorelation.Transitive ((· ≥ ·) : ℝ → ℝ → Prop) :=
  Relations.Strict.Weak.transitive le o.toStrict

theorem anti_transitive : ¬ Endorelation.AntiTransitive ((· ≥ ·) : ℝ → ℝ → Prop) :=
  Relations.Strict.Weak.not_anti_transitive le o.toStrict

theorem quasi_transitive : Endorelation.QuasiTransitive ((· ≥ ·) : ℝ → ℝ → Prop) :=
  Relations.Strict.Weak.quasi_transitive le o.toStrict

theorem well_founded : ¬ Endorelation.WellFounded ((· ≥ ·) : ℝ → ℝ → Prop) :=
  Relations.Strict.Weak.not_well_founded le o.toStrict

theorem left_total : Endorelation.LeftTotal ((· ≥ ·) : ℝ → ℝ → Prop) :=
  Relations.Strict.Weak.left_total le o.toStrict

theorem right_total : Endorelation.RightTotal ((· ≥ ·) : ℝ → ℝ → Prop) :=
  Relations.Strict.Weak.right_total le o.toStrict

theorem left_unique : ¬ Endorelation.LeftUnique ((· ≥ ·) : ℝ → ℝ → Prop) :=
  Relations.Pair.Weak.not_left_unique le o.toPair

theorem right_unique : ¬ Endorelation.RightUnique ((· ≥ ·) : ℝ → ℝ → Prop) :=
  Relations.Pair.Weak.not_right_unique le o.toPair

theorem left_euclidean : ¬ Endorelation.LeftEuclidean ((· ≥ ·) : ℝ → ℝ → Prop) :=
  Relations.Pair.Weak.not_left_euclidean le o.toPair

theorem right_euclidean : ¬ Endorelation.RightEuclidean ((· ≥ ·) : ℝ → ℝ → Prop) :=
  Relations.Pair.Weak.not_right_euclidean le o.toPair

theorem difunctional : ¬ Endorelation.Difunctional ((· ≥ ·) : ℝ → ℝ → Prop) :=
  Relations.Pair.Weak.not_difunctional le o.toPair

theorem dense : Endorelation.Dense ((· ≥ ·) : ℝ → ℝ → Prop) :=
  Relations.Strict.Weak.dense le o.toStrict

theorem incomparable : ¬ Endorelation.Incomparable ((· ≥ ·) : ℝ → ℝ → Prop) :=
  Relations.Strict.Weak.not_incomparable le o.toStrict

theorem trichotomous : ¬ Endorelation.Trichotomous ((· ≥ ·) : ℝ → ℝ → Prop) :=
  Relations.Strict.Weak.not_trichotomous le o.toStrict

theorem has_increasing_pair : ¬ Endorelation.HasIncreasingPair ((· ≥ ·) : ℝ → ℝ → Prop) :=
  Relations.Open.Weak.not_has_increasing_pair le o.toOpen

theorem has_least : ¬ Endorelation.HasLeast ((· ≥ ·) : ℝ → ℝ → Prop) :=
  Relations.Open.Weak.not_has_least le o.toOpen

theorem has_greatest : ¬ Endorelation.HasGreatest ((· ≥ ·) : ℝ → ℝ → Prop) :=
  Relations.Open.Weak.not_has_greatest le o.toOpen

theorem subsets_have_least : ¬ Endorelation.SubsetsHaveLeast ((· ≥ ·) : ℝ → ℝ → Prop) :=
  Relations.Open.Weak.not_subsets_have_least le o.toOpen

theorem comparable : Endorelation.Comparable ((· ≥ ·) : ℝ → ℝ → Prop) :=
  Relations.Total.Weak.comparable le o.toTotal

theorem set_like : Endorelation.SetLike ((· ≥ ·) : ℝ → ℝ → Prop) := Endorelation.setLike _

theorem locally_finite : ¬ Endorelation.LocallyFinite ((· ≥ ·) : ℝ → ℝ → Prop) :=
  Between.not_ge (zero_lt_one : (0 : ℝ) < 1)

theorem homogeneous : Endorelation.Homogeneous ((· ≥ ·) : ℝ → ℝ → Prop) :=
  (Moves.even_group (S := ℝ)).ge

theorem dedekind_complete : Endorelation.DedekindComplete ((· ≥ ·) : ℝ → ℝ → Prop) :=
  Complete.ge

end endorelation.real.ge
