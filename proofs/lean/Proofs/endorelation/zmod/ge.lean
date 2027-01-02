import Mathlib.Data.ZMod.Basic
import Odbas.Between
import Odbas.PartOrders

/-! (ℤ/nℤ, ≥) -/

namespace endorelation.zmod.ge
open Odbas

private theorem t (n : ℕ) [NeZero n] : Relations.Total (fun a b : ZMod n => b.val < a.val) := (PartOrders.remainders n).flip
private theorem c : Relations.Chain (fun a b : ZMod 3 => b.val < a.val) := PartOrders.remainder_row.flip
private theorem top (n : ℕ) [NeZero n] (a : ZMod n) : ¬ a.val < (0 : ZMod n).val := PartOrders.remainder_bottom n a
private theorem bottom (n : ℕ) [NeZero n] (a : ZMod n) : ¬ (-1 : ZMod n).val < a.val := PartOrders.remainder_top n a

theorem universal :
    ¬ ∀ (n : ℕ) [NeZero n], Endorelation.Universal (fun a b => a.val ≥ b.val : ZMod n → ZMod n → Prop) :=
  fun h => Relations.Pair.Weak.not_universal (PartOrders.remainder_ge 3) c.toPair (h 3)

theorem empty :
    ∀ (n : ℕ) [NeZero n], ¬ Endorelation.Empty (fun a b => a.val ≥ b.val : ZMod n → ZMod n → Prop) :=
  fun n _ => Relations.Strict.Weak.not_empty (PartOrders.remainder_ge n) (t n).toStrict

theorem identity :
    ¬ ∀ (n : ℕ) [NeZero n], Endorelation.Identity (fun a b => a.val ≥ b.val : ZMod n → ZMod n → Prop) :=
  fun h => Relations.Pair.Weak.not_identity (PartOrders.remainder_ge 3) c.toPair (h 3)

theorem anti_identity :
    ∀ (n : ℕ) [NeZero n], ¬ Endorelation.AntiIdentity (fun a b => a.val ≥ b.val : ZMod n → ZMod n → Prop) :=
  fun n _ => Relations.Strict.Weak.not_anti_identity (PartOrders.remainder_ge n) (t n).toStrict

theorem reflexive :
    ∀ (n : ℕ) [NeZero n], Endorelation.Reflexive (fun a b => a.val ≥ b.val : ZMod n → ZMod n → Prop) :=
  fun n _ => Relations.Strict.Weak.reflexive (PartOrders.remainder_ge n) (t n).toStrict

theorem anti_reflexive :
    ∀ (n : ℕ) [NeZero n], ¬ Endorelation.AntiReflexive (fun a b => a.val ≥ b.val : ZMod n → ZMod n → Prop) :=
  fun n _ => Relations.Strict.Weak.not_anti_reflexive (PartOrders.remainder_ge n) (t n).toStrict

theorem coreflexive :
    ¬ ∀ (n : ℕ) [NeZero n], Endorelation.Coreflexive (fun a b => a.val ≥ b.val : ZMod n → ZMod n → Prop) :=
  fun h => Relations.Pair.Weak.not_coreflexive (PartOrders.remainder_ge 3) c.toPair (h 3)

theorem anti_coreflexive :
    ∀ (n : ℕ) [NeZero n], ¬ Endorelation.AntiCoreflexive (fun a b => a.val ≥ b.val : ZMod n → ZMod n → Prop) :=
  fun n _ => Relations.Strict.Weak.not_anti_coreflexive (PartOrders.remainder_ge n) (t n).toStrict

theorem left_quasi_reflexive :
    ∀ (n : ℕ) [NeZero n], Endorelation.LeftQuasiReflexive (fun a b => a.val ≥ b.val : ZMod n → ZMod n → Prop) :=
  fun n _ => Relations.Strict.Weak.left_quasi_reflexive (PartOrders.remainder_ge n) (t n).toStrict

theorem right_quasi_reflexive :
    ∀ (n : ℕ) [NeZero n], Endorelation.RightQuasiReflexive (fun a b => a.val ≥ b.val : ZMod n → ZMod n → Prop) :=
  fun n _ => Relations.Strict.Weak.right_quasi_reflexive (PartOrders.remainder_ge n) (t n).toStrict

theorem symmetric :
    ¬ ∀ (n : ℕ) [NeZero n], Endorelation.Symmetric (fun a b => a.val ≥ b.val : ZMod n → ZMod n → Prop) :=
  fun h => Relations.Pair.Weak.not_symmetric (PartOrders.remainder_ge 3) c.toPair (h 3)

theorem asymmetric :
    ∀ (n : ℕ) [NeZero n], ¬ Endorelation.Asymmetric (fun a b => a.val ≥ b.val : ZMod n → ZMod n → Prop) :=
  fun n _ => Relations.Strict.Weak.not_asymmetric (PartOrders.remainder_ge n) (t n).toStrict

theorem anti_symmetric :
    ∀ (n : ℕ) [NeZero n], Endorelation.AntiSymmetric (fun a b => a.val ≥ b.val : ZMod n → ZMod n → Prop) :=
  fun n _ => Relations.Strict.Weak.anti_symmetric (PartOrders.remainder_ge n) (t n).toStrict

theorem anti_asymmetric :
    ∀ (n : ℕ) [NeZero n], ¬ Endorelation.AntiAsymmetric (fun a b => a.val ≥ b.val : ZMod n → ZMod n → Prop) :=
  fun n _ => Relations.Strict.Weak.not_anti_asymmetric (PartOrders.remainder_ge n) (t n).toStrict

theorem transitive :
    ∀ (n : ℕ) [NeZero n], Endorelation.Transitive (fun a b => a.val ≥ b.val : ZMod n → ZMod n → Prop) :=
  fun n _ => Relations.Strict.Weak.transitive (PartOrders.remainder_ge n) (t n).toStrict

theorem anti_transitive :
    ∀ (n : ℕ) [NeZero n], ¬ Endorelation.AntiTransitive (fun a b => a.val ≥ b.val : ZMod n → ZMod n → Prop) :=
  fun n _ => Relations.Strict.Weak.not_anti_transitive (PartOrders.remainder_ge n) (t n).toStrict

theorem quasi_transitive :
    ∀ (n : ℕ) [NeZero n], Endorelation.QuasiTransitive (fun a b => a.val ≥ b.val : ZMod n → ZMod n → Prop) :=
  fun n _ => Relations.Strict.Weak.quasi_transitive (PartOrders.remainder_ge n) (t n).toStrict

theorem well_founded :
    ∀ (n : ℕ) [NeZero n], ¬ Endorelation.WellFounded (fun a b => a.val ≥ b.val : ZMod n → ZMod n → Prop) :=
  fun n _ => Relations.Strict.Weak.not_well_founded (PartOrders.remainder_ge n) (t n).toStrict

theorem left_total :
    ∀ (n : ℕ) [NeZero n], Endorelation.LeftTotal (fun a b => a.val ≥ b.val : ZMod n → ZMod n → Prop) :=
  fun n _ => Relations.Strict.Weak.left_total (PartOrders.remainder_ge n) (t n).toStrict

theorem right_total :
    ∀ (n : ℕ) [NeZero n], Endorelation.RightTotal (fun a b => a.val ≥ b.val : ZMod n → ZMod n → Prop) :=
  fun n _ => Relations.Strict.Weak.right_total (PartOrders.remainder_ge n) (t n).toStrict

theorem left_unique :
    ¬ ∀ (n : ℕ) [NeZero n], Endorelation.LeftUnique (fun a b => a.val ≥ b.val : ZMod n → ZMod n → Prop) :=
  fun h => Relations.Pair.Weak.not_left_unique (PartOrders.remainder_ge 3) c.toPair (h 3)

theorem right_unique :
    ¬ ∀ (n : ℕ) [NeZero n], Endorelation.RightUnique (fun a b => a.val ≥ b.val : ZMod n → ZMod n → Prop) :=
  fun h => Relations.Pair.Weak.not_right_unique (PartOrders.remainder_ge 3) c.toPair (h 3)

theorem left_euclidean :
    ¬ ∀ (n : ℕ) [NeZero n], Endorelation.LeftEuclidean (fun a b => a.val ≥ b.val : ZMod n → ZMod n → Prop) :=
  fun h => Relations.Pair.Weak.not_left_euclidean (PartOrders.remainder_ge 3) c.toPair (h 3)

theorem right_euclidean :
    ¬ ∀ (n : ℕ) [NeZero n], Endorelation.RightEuclidean (fun a b => a.val ≥ b.val : ZMod n → ZMod n → Prop) :=
  fun h => Relations.Pair.Weak.not_right_euclidean (PartOrders.remainder_ge 3) c.toPair (h 3)

theorem difunctional :
    ¬ ∀ (n : ℕ) [NeZero n], Endorelation.Difunctional (fun a b => a.val ≥ b.val : ZMod n → ZMod n → Prop) :=
  fun h => Relations.Pair.Weak.not_difunctional (PartOrders.remainder_ge 3) c.toPair (h 3)

theorem dense :
    ∀ (n : ℕ) [NeZero n], Endorelation.Dense (fun a b => a.val ≥ b.val : ZMod n → ZMod n → Prop) :=
  fun n _ => Relations.Strict.Weak.dense (PartOrders.remainder_ge n) (t n).toStrict

theorem comparable :
    ∀ (n : ℕ) [NeZero n], Endorelation.Comparable (fun a b => a.val ≥ b.val : ZMod n → ZMod n → Prop) :=
  fun n _ => Relations.Total.Weak.comparable (PartOrders.remainder_ge n) (t n)

theorem incomparable :
    ∀ (n : ℕ) [NeZero n], ¬ Endorelation.Incomparable (fun a b => a.val ≥ b.val : ZMod n → ZMod n → Prop) :=
  fun n _ => Relations.Strict.Weak.not_incomparable (PartOrders.remainder_ge n) (t n).toStrict

theorem has_increasing_pair :
    ∀ (n : ℕ) [NeZero n], Endorelation.HasIncreasingPair (fun a b => a.val ≥ b.val : ZMod n → ZMod n → Prop) :=
  fun n _ => Relations.has_increasing_pair (PartOrders.remainder_ge n) (t n) (PartOrders.remainder_wf' n)

theorem has_least :
    ∀ (n : ℕ) [NeZero n], Endorelation.HasLeast (fun a b => a.val ≥ b.val : ZMod n → ZMod n → Prop) :=
  fun n _ => Relations.has_least (PartOrders.remainder_ge n) fun _ => (t n).above (bottom n)

theorem has_greatest :
    ∀ (n : ℕ) [NeZero n], Endorelation.HasGreatest (fun a b => a.val ≥ b.val : ZMod n → ZMod n → Prop) :=
  fun n _ => Relations.has_greatest (PartOrders.remainder_ge n) fun _ => (t n).below (top n)

theorem subsets_have_least :
    ∀ (n : ℕ) [NeZero n], Endorelation.SubsetsHaveLeast (fun a b => a.val ≥ b.val : ZMod n → ZMod n → Prop) :=
  fun n _ => Relations.subsets_have_least (PartOrders.remainder_ge n) (t n) (PartOrders.remainder_wf' n)

theorem trichotomous :
    ∀ (n : ℕ) [NeZero n], ¬ Endorelation.Trichotomous (fun a b => a.val ≥ b.val : ZMod n → ZMod n → Prop) :=
  fun n _ => Relations.Strict.Weak.not_trichotomous (PartOrders.remainder_ge n) (t n).toStrict

theorem many_to_many :
    ¬ ∀ (n : ℕ) [NeZero n], Endorelation.ManyToMany (fun a b => a.val ≥ b.val : ZMod n → ZMod n → Prop) :=
  fun h => (h 1).1 (by unfold Endorelation.LeftUnique; decide)

theorem set_like :
    ∀ (n : ℕ) [NeZero n], Endorelation.SetLike (fun a b => a.val ≥ b.val : ZMod n → ZMod n → Prop) :=
  fun n _ => Endorelation.setLike _

theorem locally_finite :
    ∀ (n : ℕ) [NeZero n], Endorelation.LocallyFinite (fun a b => a.val ≥ b.val : ZMod n → ZMod n → Prop) :=
  fun n _ => Between.finite

end endorelation.zmod.ge
