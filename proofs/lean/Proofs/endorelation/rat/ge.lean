import Mathlib.Algebra.CharZero.Infinite
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.Ring.Rat
import Odbas.Relations

/-! (ℚ, ≥) -/

namespace endorelation.rat.ge
open Odbas

private theorem o' : Relations.Line (· < · : ℚ → ℚ → Prop) := Relations.line ℚ
private theorem o : Relations.Line (fun a b : ℚ => b < a) := o'.flip
private theorem le (a b : ℚ) : b ≤ a ↔ b < a ∨ a = b := (Relations.le_iff b a).trans (or_congr Iff.rfl eq_comm)

theorem universal : ¬ Endorelation.Universal ((· ≥ ·) : ℚ → ℚ → Prop) :=
  Relations.Open.Weak.not_universal le o.toOpen

theorem empty : ¬ Endorelation.Empty ((· ≥ ·) : ℚ → ℚ → Prop) :=
  Relations.Open.Weak.not_empty le o.toOpen

theorem identity : ¬ Endorelation.Identity ((· ≥ ·) : ℚ → ℚ → Prop) :=
  Relations.Open.Weak.not_identity le o.toOpen

theorem anti_identity : ¬ Endorelation.AntiIdentity ((· ≥ ·) : ℚ → ℚ → Prop) :=
  Relations.Open.Weak.not_anti_identity le o.toOpen

theorem reflexive : Endorelation.Reflexive ((· ≥ ·) : ℚ → ℚ → Prop) :=
  Relations.Open.Weak.reflexive le o.toOpen

theorem anti_reflexive : ¬ Endorelation.AntiReflexive ((· ≥ ·) : ℚ → ℚ → Prop) :=
  Relations.Open.Weak.not_anti_reflexive le o.toOpen

theorem coreflexive : ¬ Endorelation.Coreflexive ((· ≥ ·) : ℚ → ℚ → Prop) :=
  Relations.Open.Weak.not_coreflexive le o.toOpen

theorem anti_coreflexive : ¬ Endorelation.AntiCoreflexive ((· ≥ ·) : ℚ → ℚ → Prop) :=
  Relations.Open.Weak.not_anti_coreflexive le o.toOpen

theorem left_quasi_reflexive : Endorelation.LeftQuasiReflexive ((· ≥ ·) : ℚ → ℚ → Prop) :=
  Relations.Open.Weak.left_quasi_reflexive le o.toOpen

theorem right_quasi_reflexive : Endorelation.RightQuasiReflexive ((· ≥ ·) : ℚ → ℚ → Prop) :=
  Relations.Open.Weak.right_quasi_reflexive le o.toOpen

theorem symmetric : ¬ Endorelation.Symmetric ((· ≥ ·) : ℚ → ℚ → Prop) :=
  Relations.Open.Weak.not_symmetric le o.toOpen

theorem asymmetric : ¬ Endorelation.Asymmetric ((· ≥ ·) : ℚ → ℚ → Prop) :=
  Relations.Open.Weak.not_asymmetric le o.toOpen

theorem anti_symmetric : Endorelation.AntiSymmetric ((· ≥ ·) : ℚ → ℚ → Prop) :=
  Relations.Open.Weak.anti_symmetric le o.toOpen

theorem anti_asymmetric : ¬ Endorelation.AntiAsymmetric ((· ≥ ·) : ℚ → ℚ → Prop) :=
  Relations.Open.Weak.not_anti_asymmetric le o.toOpen

theorem transitive : Endorelation.Transitive ((· ≥ ·) : ℚ → ℚ → Prop) :=
  Relations.Open.Weak.transitive le o.toOpen

theorem anti_transitive : ¬ Endorelation.AntiTransitive ((· ≥ ·) : ℚ → ℚ → Prop) :=
  Relations.Open.Weak.not_anti_transitive le o.toOpen

theorem quasi_transitive : Endorelation.QuasiTransitive ((· ≥ ·) : ℚ → ℚ → Prop) :=
  Relations.Open.Weak.quasi_transitive le o.toOpen

theorem well_founded : ¬ Endorelation.WellFounded ((· ≥ ·) : ℚ → ℚ → Prop) :=
  Relations.Open.Weak.not_well_founded le o.toOpen

theorem left_total : Endorelation.LeftTotal ((· ≥ ·) : ℚ → ℚ → Prop) :=
  Relations.Open.Weak.left_total le o.toOpen

theorem right_total : Endorelation.RightTotal ((· ≥ ·) : ℚ → ℚ → Prop) :=
  Relations.Open.Weak.right_total le o.toOpen

theorem left_unique : ¬ Endorelation.LeftUnique ((· ≥ ·) : ℚ → ℚ → Prop) :=
  Relations.Open.Weak.not_left_unique le o.toOpen

theorem right_unique : ¬ Endorelation.RightUnique ((· ≥ ·) : ℚ → ℚ → Prop) :=
  Relations.Open.Weak.not_right_unique le o.toOpen

theorem left_euclidean : ¬ Endorelation.LeftEuclidean ((· ≥ ·) : ℚ → ℚ → Prop) :=
  Relations.Open.Weak.not_left_euclidean le o.toOpen

theorem right_euclidean : ¬ Endorelation.RightEuclidean ((· ≥ ·) : ℚ → ℚ → Prop) :=
  Relations.Open.Weak.not_right_euclidean le o.toOpen

theorem difunctional : ¬ Endorelation.Difunctional ((· ≥ ·) : ℚ → ℚ → Prop) :=
  Relations.Open.Weak.not_difunctional le o.toOpen

theorem dense : Endorelation.Dense ((· ≥ ·) : ℚ → ℚ → Prop) :=
  Relations.Open.Weak.dense le o.toOpen

theorem incomparable : ¬ Endorelation.Incomparable ((· ≥ ·) : ℚ → ℚ → Prop) :=
  Relations.Open.Weak.not_incomparable le o.toOpen

theorem trichotomous : ¬ Endorelation.Trichotomous ((· ≥ ·) : ℚ → ℚ → Prop) :=
  Relations.Open.Weak.not_trichotomous le o.toOpen

theorem has_increasing_pair : ¬ Endorelation.HasIncreasingPair ((· ≥ ·) : ℚ → ℚ → Prop) :=
  Relations.Open.Weak.not_has_increasing_pair le o.toOpen

theorem has_least : ¬ Endorelation.HasLeast ((· ≥ ·) : ℚ → ℚ → Prop) :=
  Relations.Open.Weak.not_has_least le o.toOpen

theorem has_greatest : ¬ Endorelation.HasGreatest ((· ≥ ·) : ℚ → ℚ → Prop) :=
  Relations.Open.Weak.not_has_greatest le o.toOpen

theorem subsets_have_least : ¬ Endorelation.SubsetsHaveLeast ((· ≥ ·) : ℚ → ℚ → Prop) :=
  Relations.Open.Weak.not_subsets_have_least le o.toOpen

theorem comparable : Endorelation.Comparable ((· ≥ ·) : ℚ → ℚ → Prop) :=
  Relations.Line.Weak.comparable le o

theorem set_like : Endorelation.SetLike ((· ≥ ·) : ℚ → ℚ → Prop) := Endorelation.setLike _

end endorelation.rat.ge
