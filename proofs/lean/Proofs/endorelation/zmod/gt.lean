import Mathlib.Data.ZMod.Basic
import Odbas.Between
import Odbas.Moves
import Odbas.NearMisses
import Odbas.PartOrders
import Odbas.RelationMoves

/-! (ℤ/nℤ, >) -/

namespace endorelation.zmod.gt
open Odbas

private theorem t (n : ℕ) [NeZero n] : Relations.Total (fun a b : ZMod n => b.val < a.val) := (PartOrders.remainders n).flip
private theorem c : Relations.Chain (fun a b : ZMod 3 => b.val < a.val) := PartOrders.remainder_row.flip
private theorem top (n : ℕ) [NeZero n] (a : ZMod n) : ¬ a.val < (0 : ZMod n).val := PartOrders.remainder_bottom n a
private theorem bottom (n : ℕ) [NeZero n] (a : ZMod n) : ¬ (-1 : ZMod n).val < a.val := PartOrders.remainder_top n a

theorem universal :
    ∀ (n : ℕ) [NeZero n], ¬ Endorelation.Universal (fun a b => a.val > b.val : ZMod n → ZMod n → Prop) :=
  fun n _ => Relations.Strict.not_universal (t n).toStrict

theorem empty :
    ¬ ∀ (n : ℕ) [NeZero n], Endorelation.Empty (fun a b => a.val > b.val : ZMod n → ZMod n → Prop) :=
  fun h => Relations.Pair.not_empty c.toPair (h 3)

theorem identity :
    ∀ (n : ℕ) [NeZero n], ¬ Endorelation.Identity (fun a b => a.val > b.val : ZMod n → ZMod n → Prop) :=
  fun n _ => Relations.Strict.not_identity (t n).toStrict

theorem anti_identity :
    ¬ ∀ (n : ℕ) [NeZero n], Endorelation.AntiIdentity (fun a b => a.val > b.val : ZMod n → ZMod n → Prop) :=
  fun h => Relations.Pair.not_anti_identity c.toPair (h 3)

theorem reflexive :
    ∀ (n : ℕ) [NeZero n], ¬ Endorelation.Reflexive (fun a b => a.val > b.val : ZMod n → ZMod n → Prop) :=
  fun n _ => Relations.Strict.not_reflexive (t n).toStrict

theorem anti_reflexive :
    ∀ (n : ℕ) [NeZero n], Endorelation.AntiReflexive (fun a b => a.val > b.val : ZMod n → ZMod n → Prop) :=
  fun n _ => Relations.Strict.anti_reflexive (t n).toStrict

theorem coreflexive :
    ¬ ∀ (n : ℕ) [NeZero n], Endorelation.Coreflexive (fun a b => a.val > b.val : ZMod n → ZMod n → Prop) :=
  fun h => Relations.Pair.not_coreflexive c.toPair (h 3)

theorem anti_coreflexive :
    ∀ (n : ℕ) [NeZero n], Endorelation.AntiCoreflexive (fun a b => a.val > b.val : ZMod n → ZMod n → Prop) :=
  fun n _ => Relations.Strict.anti_coreflexive (t n).toStrict

theorem left_quasi_reflexive :
    ¬ ∀ (n : ℕ) [NeZero n], Endorelation.LeftQuasiReflexive (fun a b => a.val > b.val : ZMod n → ZMod n → Prop) :=
  fun h => Relations.Pair.not_left_quasi_reflexive c.toPair (h 3)

theorem right_quasi_reflexive :
    ¬ ∀ (n : ℕ) [NeZero n], Endorelation.RightQuasiReflexive (fun a b => a.val > b.val : ZMod n → ZMod n → Prop) :=
  fun h => Relations.Pair.not_right_quasi_reflexive c.toPair (h 3)

theorem symmetric :
    ¬ ∀ (n : ℕ) [NeZero n], Endorelation.Symmetric (fun a b => a.val > b.val : ZMod n → ZMod n → Prop) :=
  fun h => Relations.Pair.not_symmetric c.toPair (h 3)

theorem asymmetric :
    ∀ (n : ℕ) [NeZero n], Endorelation.Asymmetric (fun a b => a.val > b.val : ZMod n → ZMod n → Prop) :=
  fun n _ => Relations.Strict.asymmetric (t n).toStrict

theorem anti_symmetric :
    ∀ (n : ℕ) [NeZero n], Endorelation.AntiSymmetric (fun a b => a.val > b.val : ZMod n → ZMod n → Prop) :=
  fun n _ => Relations.Strict.anti_symmetric (t n).toStrict

theorem anti_asymmetric :
    ∀ (n : ℕ) [NeZero n], Endorelation.AntiAsymmetric (fun a b => a.val > b.val : ZMod n → ZMod n → Prop) :=
  fun n _ => Relations.Strict.anti_asymmetric (t n).toStrict

theorem transitive :
    ∀ (n : ℕ) [NeZero n], Endorelation.Transitive (fun a b => a.val > b.val : ZMod n → ZMod n → Prop) :=
  fun n _ => Relations.Strict.transitive (t n).toStrict

theorem anti_transitive :
    ¬ ∀ (n : ℕ) [NeZero n], Endorelation.AntiTransitive (fun a b => a.val > b.val : ZMod n → ZMod n → Prop) :=
  fun h => Relations.Chain.not_anti_transitive c (h 3)

theorem quasi_transitive :
    ∀ (n : ℕ) [NeZero n], Endorelation.QuasiTransitive (fun a b => a.val > b.val : ZMod n → ZMod n → Prop) :=
  fun n _ => Relations.Strict.quasi_transitive (t n).toStrict

theorem well_founded :
    ∀ (n : ℕ) [NeZero n], Endorelation.WellFounded (fun a b => a.val > b.val : ZMod n → ZMod n → Prop) :=
  fun n _ => Relations.well_founded (PartOrders.remainder_wf' n)

theorem left_total :
    ∀ (n : ℕ) [NeZero n], ¬ Endorelation.LeftTotal (fun a b => a.val > b.val : ZMod n → ZMod n → Prop) :=
  fun n _ => Relations.not_left_total (top n)

theorem left_total_except :
    ∀ (n : ℕ) [NeZero n], Endorelation.Except.LeftTotal (fun a b => a.val > b.val : ZMod n → ZMod n → Prop) 0 :=
  fun n _ => (t n).left_total_except (top n)

theorem right_total :
    ∀ (n : ℕ) [NeZero n], ¬ Endorelation.RightTotal (fun a b => a.val > b.val : ZMod n → ZMod n → Prop) :=
  fun n _ => Relations.not_right_total (bottom n)

theorem right_total_except :
    ∀ (n : ℕ) [NeZero n], Endorelation.Except.RightTotal (fun a b => a.val > b.val : ZMod n → ZMod n → Prop) (-1) :=
  fun n _ => (t n).right_total_except (bottom n)

theorem left_unique :
    ¬ ∀ (n : ℕ) [NeZero n], Endorelation.LeftUnique (fun a b => a.val > b.val : ZMod n → ZMod n → Prop) :=
  fun h => Relations.Chain.not_left_unique c (h 3)

theorem right_unique :
    ¬ ∀ (n : ℕ) [NeZero n], Endorelation.RightUnique (fun a b => a.val > b.val : ZMod n → ZMod n → Prop) :=
  fun h => Relations.Chain.not_right_unique c (h 3)

theorem left_euclidean :
    ¬ ∀ (n : ℕ) [NeZero n], Endorelation.LeftEuclidean (fun a b => a.val > b.val : ZMod n → ZMod n → Prop) :=
  fun h => Relations.Pair.not_left_euclidean c.toPair (h 3)

theorem right_euclidean :
    ¬ ∀ (n : ℕ) [NeZero n], Endorelation.RightEuclidean (fun a b => a.val > b.val : ZMod n → ZMod n → Prop) :=
  fun h => Relations.Pair.not_right_euclidean c.toPair (h 3)

theorem difunctional :
    ¬ ∀ (n : ℕ) [NeZero n], Endorelation.Difunctional (fun a b => a.val > b.val : ZMod n → ZMod n → Prop) :=
  fun h => Relations.Chain.not_difunctional c (h 3)

theorem dense :
    ¬ ∀ (n : ℕ) [NeZero n], Endorelation.Dense (fun a b => a.val > b.val : ZMod n → ZMod n → Prop) :=
  fun h => PartOrders.remainder_gap 3 (fun a b k => (h 3 b a k).imp fun _ => And.symm)

theorem comparable :
    ∀ (n : ℕ) [NeZero n], ¬ Endorelation.Comparable (fun a b => a.val > b.val : ZMod n → ZMod n → Prop) :=
  fun n _ => Relations.Strict.not_comparable (t n).toStrict

theorem incomparable :
    ¬ ∀ (n : ℕ) [NeZero n], Endorelation.Incomparable (fun a b => a.val > b.val : ZMod n → ZMod n → Prop) :=
  fun h => Relations.Pair.not_incomparable c.toPair (h 3)

theorem has_increasing_pair :
    ∀ (n : ℕ) [NeZero n], ¬ Endorelation.HasIncreasingPair (fun a b => a.val > b.val : ZMod n → ZMod n → Prop) :=
  fun n _ => Relations.Strict.not_has_increasing_pair (t n).toStrict

theorem has_least :
    ∀ (n : ℕ) [NeZero n], ¬ Endorelation.HasLeast (fun a b => a.val > b.val : ZMod n → ZMod n → Prop) :=
  fun n _ => Relations.Strict.not_has_least (t n).toStrict

theorem has_least_except :
    ∀ (n : ℕ) [NeZero n], Endorelation.Except.HasLeast (fun a b => a.val > b.val : ZMod n → ZMod n → Prop) (-1) :=
  fun n _ => (t n).has_least_except (bottom n)

theorem has_greatest :
    ∀ (n : ℕ) [NeZero n], ¬ Endorelation.HasGreatest (fun a b => a.val > b.val : ZMod n → ZMod n → Prop) :=
  fun n _ => Relations.Strict.not_has_greatest (t n).toStrict

theorem has_greatest_except :
    ∀ (n : ℕ) [NeZero n], Endorelation.Except.HasGreatest (fun a b => a.val > b.val : ZMod n → ZMod n → Prop) 0 :=
  fun n _ => (t n).has_greatest_except (top n)

theorem subsets_have_least :
    ∀ (n : ℕ) [NeZero n], ¬ Endorelation.SubsetsHaveLeast (fun a b => a.val > b.val : ZMod n → ZMod n → Prop) :=
  fun n _ => Relations.Strict.not_subsets_have_least (t n).toStrict

theorem cotransitive :
    ∀ (n : ℕ) [NeZero n], Endorelation.Cotransitive (fun a b => a.val > b.val : ZMod n → ZMod n → Prop) :=
  fun n _ => Relations.Total.cotransitive (t n)

theorem complete :
    ∀ (n : ℕ) [NeZero n], Endorelation.Complete (fun a b => a.val > b.val : ZMod n → ZMod n → Prop) :=
  fun n _ => Relations.Total.complete (t n)

theorem transitivity_of_incomparability :
    ∀ (n : ℕ) [NeZero n], Endorelation.TransitivityOfIncomparability (fun a b => a.val > b.val : ZMod n → ZMod n → Prop) :=
  fun n _ => Relations.Total.transitivity_of_incomparability (t n)

theorem trichotomous :
    ∀ (n : ℕ) [NeZero n], Endorelation.Trichotomous (fun a b => a.val > b.val : ZMod n → ZMod n → Prop) :=
  fun n _ => Relations.Total.trichotomous (t n)

theorem ferrers :
    ∀ (n : ℕ) [NeZero n], Endorelation.Ferrers (fun a b => a.val > b.val : ZMod n → ZMod n → Prop) :=
  fun n _ => Relations.Total.ferrers (t n)

theorem semitransitive :
    ∀ (n : ℕ) [NeZero n], Endorelation.Semitransitive (fun a b => a.val > b.val : ZMod n → ZMod n → Prop) :=
  fun n _ => Relations.Total.semitransitive (t n)

theorem upward_directed :
    ∀ (n : ℕ) [NeZero n], ¬ Endorelation.UpwardDirected (fun a b => a.val > b.val : ZMod n → ZMod n → Prop) :=
  fun n _ => Relations.not_upward_directed (top n)

theorem upward_directed_except :
    ∀ (n : ℕ) [NeZero n], Endorelation.Except.UpwardDirected (fun a b => a.val > b.val : ZMod n → ZMod n → Prop) 0 :=
  fun n _ => (t n).upward_directed_except (top n)

theorem downward_directed :
    ∀ (n : ℕ) [NeZero n], ¬ Endorelation.DownwardDirected (fun a b => a.val > b.val : ZMod n → ZMod n → Prop) :=
  fun n _ => Relations.not_downward_directed (bottom n)

theorem downward_directed_except :
    ∀ (n : ℕ) [NeZero n], Endorelation.Except.DownwardDirected (fun a b => a.val > b.val : ZMod n → ZMod n → Prop) (-1) :=
  fun n _ => (t n).downward_directed_except (bottom n)

theorem many_to_many :
    ¬ ∀ (n : ℕ) [NeZero n], Endorelation.ManyToMany (fun a b => a.val > b.val : ZMod n → ZMod n → Prop) :=
  fun h => (h 1).1 (by unfold Endorelation.LeftUnique; decide)

theorem set_like :
    ∀ (n : ℕ) [NeZero n], Endorelation.SetLike (fun a b => a.val > b.val : ZMod n → ZMod n → Prop) :=
  fun n _ => Endorelation.setLike _

theorem locally_finite :
    ∀ (n : ℕ) [NeZero n], Endorelation.LocallyFinite (fun a b => a.val > b.val : ZMod n → ZMod n → Prop) :=
  fun n _ => Between.finite

theorem homogeneous :
    ¬ ∀ (n : ℕ) [NeZero n], Endorelation.Homogeneous (fun a b => a.val > b.val : ZMod n → ZMod n → Prop) :=
  fun h => Moves.not_of_last (S := ZMod 2) (a := 1) (b := 0) (c := 0) (by decide) (by decide) (h 2)

theorem conversely_well_founded :
    ∀ (n : ℕ) [NeZero n], Endorelation.ConverselyWellFounded (fun a b => a.val > b.val : ZMod n → ZMod n → Prop) :=
  fun n _ => RelationMoves.ends (fun _ _ _ h k => lt_trans k h) fun _ => lt_irrefl _

theorem circular :
    ¬ ∀ (n : ℕ) [NeZero n], Endorelation.Circular (fun a b => a.val > b.val : ZMod n → ZMod n → Prop) :=
  fun h => absurd (h 3 2 1 0 (by decide) (by decide)) (by decide)

end endorelation.zmod.gt
