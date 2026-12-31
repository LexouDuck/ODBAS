import Mathlib.Algebra.CharZero.Infinite
import Mathlib.Algebra.Order.Field.Basic
import Odbas.Relations

/-! (ℝ, ≥) -/

namespace endorelation.real.ge
open Odbas

private theorem o' : Relations.Line (· < · : ℝ → ℝ → Prop) := Relations.line ℝ
private theorem o : Relations.Line (fun a b : ℝ => b < a) := o'.flip
private theorem le (a b : ℝ) : b ≤ a ↔ b < a ∨ a = b := (Relations.le_iff b a).trans (or_congr Iff.rfl eq_comm)

theorem universal : ¬ Endorelation.Universal ((· ≥ ·) : ℝ → ℝ → Prop) :=
  Relations.Open.Weak.not_universal le o.toOpen

theorem empty : ¬ Endorelation.Empty ((· ≥ ·) : ℝ → ℝ → Prop) :=
  Relations.Open.Weak.not_empty le o.toOpen

theorem identity : ¬ Endorelation.Identity ((· ≥ ·) : ℝ → ℝ → Prop) :=
  Relations.Open.Weak.not_identity le o.toOpen

theorem anti_identity : ¬ Endorelation.AntiIdentity ((· ≥ ·) : ℝ → ℝ → Prop) :=
  Relations.Open.Weak.not_anti_identity le o.toOpen

theorem reflexive : Endorelation.Reflexive ((· ≥ ·) : ℝ → ℝ → Prop) :=
  Relations.Open.Weak.reflexive le o.toOpen

theorem anti_reflexive : ¬ Endorelation.AntiReflexive ((· ≥ ·) : ℝ → ℝ → Prop) :=
  Relations.Open.Weak.not_anti_reflexive le o.toOpen

theorem coreflexive : ¬ Endorelation.Coreflexive ((· ≥ ·) : ℝ → ℝ → Prop) :=
  Relations.Open.Weak.not_coreflexive le o.toOpen

theorem anti_coreflexive : ¬ Endorelation.AntiCoreflexive ((· ≥ ·) : ℝ → ℝ → Prop) :=
  Relations.Open.Weak.not_anti_coreflexive le o.toOpen

theorem left_quasi_reflexive : Endorelation.LeftQuasiReflexive ((· ≥ ·) : ℝ → ℝ → Prop) :=
  Relations.Open.Weak.left_quasi_reflexive le o.toOpen

theorem right_quasi_reflexive : Endorelation.RightQuasiReflexive ((· ≥ ·) : ℝ → ℝ → Prop) :=
  Relations.Open.Weak.right_quasi_reflexive le o.toOpen

theorem symmetric : ¬ Endorelation.Symmetric ((· ≥ ·) : ℝ → ℝ → Prop) :=
  Relations.Open.Weak.not_symmetric le o.toOpen

theorem asymmetric : ¬ Endorelation.Asymmetric ((· ≥ ·) : ℝ → ℝ → Prop) :=
  Relations.Open.Weak.not_asymmetric le o.toOpen

theorem anti_symmetric : Endorelation.AntiSymmetric ((· ≥ ·) : ℝ → ℝ → Prop) :=
  Relations.Open.Weak.anti_symmetric le o.toOpen

theorem anti_asymmetric : ¬ Endorelation.AntiAsymmetric ((· ≥ ·) : ℝ → ℝ → Prop) :=
  Relations.Open.Weak.not_anti_asymmetric le o.toOpen

theorem transitive : Endorelation.Transitive ((· ≥ ·) : ℝ → ℝ → Prop) :=
  Relations.Open.Weak.transitive le o.toOpen

theorem anti_transitive : ¬ Endorelation.AntiTransitive ((· ≥ ·) : ℝ → ℝ → Prop) :=
  Relations.Open.Weak.not_anti_transitive le o.toOpen

theorem quasi_transitive : Endorelation.QuasiTransitive ((· ≥ ·) : ℝ → ℝ → Prop) :=
  Relations.Open.Weak.quasi_transitive le o.toOpen

theorem well_founded : ¬ Endorelation.WellFounded ((· ≥ ·) : ℝ → ℝ → Prop) :=
  Relations.Open.Weak.not_well_founded le o.toOpen

theorem left_total : Endorelation.LeftTotal ((· ≥ ·) : ℝ → ℝ → Prop) :=
  Relations.Open.Weak.left_total le o.toOpen

theorem right_total : Endorelation.RightTotal ((· ≥ ·) : ℝ → ℝ → Prop) :=
  Relations.Open.Weak.right_total le o.toOpen

theorem left_unique : ¬ Endorelation.LeftUnique ((· ≥ ·) : ℝ → ℝ → Prop) :=
  Relations.Open.Weak.not_left_unique le o.toOpen

theorem right_unique : ¬ Endorelation.RightUnique ((· ≥ ·) : ℝ → ℝ → Prop) :=
  Relations.Open.Weak.not_right_unique le o.toOpen

theorem left_euclidean : ¬ Endorelation.LeftEuclidean ((· ≥ ·) : ℝ → ℝ → Prop) :=
  Relations.Open.Weak.not_left_euclidean le o.toOpen

theorem right_euclidean : ¬ Endorelation.RightEuclidean ((· ≥ ·) : ℝ → ℝ → Prop) :=
  Relations.Open.Weak.not_right_euclidean le o.toOpen

theorem difunctional : ¬ Endorelation.Difunctional ((· ≥ ·) : ℝ → ℝ → Prop) :=
  Relations.Open.Weak.not_difunctional le o.toOpen

theorem dense : Endorelation.Dense ((· ≥ ·) : ℝ → ℝ → Prop) :=
  Relations.Open.Weak.dense le o.toOpen

theorem incomparable : ¬ Endorelation.Incomparable ((· ≥ ·) : ℝ → ℝ → Prop) :=
  Relations.Open.Weak.not_incomparable le o.toOpen

theorem trichotomous : ¬ Endorelation.Trichotomous ((· ≥ ·) : ℝ → ℝ → Prop) :=
  Relations.Open.Weak.not_trichotomous le o.toOpen

theorem has_increasing_pair : ¬ Endorelation.HasIncreasingPair ((· ≥ ·) : ℝ → ℝ → Prop) :=
  Relations.Open.Weak.not_has_increasing_pair le o.toOpen

theorem has_least : ¬ Endorelation.HasLeast ((· ≥ ·) : ℝ → ℝ → Prop) :=
  Relations.Open.Weak.not_has_least le o.toOpen

theorem has_greatest : ¬ Endorelation.HasGreatest ((· ≥ ·) : ℝ → ℝ → Prop) :=
  Relations.Open.Weak.not_has_greatest le o.toOpen

theorem subsets_have_least : ¬ Endorelation.SubsetsHaveLeast ((· ≥ ·) : ℝ → ℝ → Prop) :=
  Relations.Open.Weak.not_subsets_have_least le o.toOpen

theorem comparable : Endorelation.Comparable ((· ≥ ·) : ℝ → ℝ → Prop) :=
  Relations.Line.Weak.comparable le o

theorem set_like : Endorelation.SetLike ((· ≥ ·) : ℝ → ℝ → Prop) := Endorelation.setLike _

end endorelation.real.ge
