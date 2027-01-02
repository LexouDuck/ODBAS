import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.ZMod.Basic
import Odbas.Between
import Odbas.Moves
import Odbas.NearMisses
import Odbas.PartOrders
import Odbas.RelationMoves

/-! (𝔽ₚ, >) -/

namespace endorelation.fp.gt
open Odbas

private instance : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
private instance (p : ℕ) [Fact p.Prime] : Fact (1 < p) := ⟨(Fact.out : p.Prime).one_lt⟩
private theorem t (p : ℕ) [NeZero p] : Relations.Total (fun a b : ZMod p => b.val < a.val) := (PartOrders.remainders p).flip
private theorem two (p : ℕ) [Fact p.Prime] : Relations.Pair (fun a b : ZMod p => b.val < a.val) := (PartOrders.remainder_pair p).flip
private theorem c : Relations.Chain (fun a b : ZMod 3 => b.val < a.val) := PartOrders.remainder_row.flip
private theorem top (p : ℕ) [NeZero p] (a : ZMod p) : ¬ a.val < (0 : ZMod p).val := PartOrders.remainder_bottom p a
private theorem bottom (p : ℕ) [NeZero p] (a : ZMod p) : ¬ (-1 : ZMod p).val < a.val := PartOrders.remainder_top p a

theorem universal :
    ∀ (p : ℕ) [Fact p.Prime], ¬ Endorelation.Universal (fun a b => a.val > b.val : ZMod p → ZMod p → Prop) :=
  fun p _ => Relations.Strict.not_universal (t p).toStrict

theorem empty :
    ∀ (p : ℕ) [Fact p.Prime], ¬ Endorelation.Empty (fun a b => a.val > b.val : ZMod p → ZMod p → Prop) :=
  fun p _ => Relations.Pair.not_empty (two p)

theorem identity :
    ∀ (p : ℕ) [Fact p.Prime], ¬ Endorelation.Identity (fun a b => a.val > b.val : ZMod p → ZMod p → Prop) :=
  fun p _ => Relations.Strict.not_identity (t p).toStrict

theorem anti_identity :
    ∀ (p : ℕ) [Fact p.Prime], ¬ Endorelation.AntiIdentity (fun a b => a.val > b.val : ZMod p → ZMod p → Prop) :=
  fun p _ => Relations.Pair.not_anti_identity (two p)

theorem reflexive :
    ∀ (p : ℕ) [Fact p.Prime], ¬ Endorelation.Reflexive (fun a b => a.val > b.val : ZMod p → ZMod p → Prop) :=
  fun p _ => Relations.Strict.not_reflexive (t p).toStrict

theorem anti_reflexive :
    ∀ (p : ℕ) [Fact p.Prime], Endorelation.AntiReflexive (fun a b => a.val > b.val : ZMod p → ZMod p → Prop) :=
  fun p _ => Relations.Strict.anti_reflexive (t p).toStrict

theorem coreflexive :
    ∀ (p : ℕ) [Fact p.Prime], ¬ Endorelation.Coreflexive (fun a b => a.val > b.val : ZMod p → ZMod p → Prop) :=
  fun p _ => Relations.Pair.not_coreflexive (two p)

theorem anti_coreflexive :
    ∀ (p : ℕ) [Fact p.Prime], Endorelation.AntiCoreflexive (fun a b => a.val > b.val : ZMod p → ZMod p → Prop) :=
  fun p _ => Relations.Strict.anti_coreflexive (t p).toStrict

theorem left_quasi_reflexive :
    ∀ (p : ℕ) [Fact p.Prime], ¬ Endorelation.LeftQuasiReflexive (fun a b => a.val > b.val : ZMod p → ZMod p → Prop) :=
  fun p _ => Relations.Pair.not_left_quasi_reflexive (two p)

theorem right_quasi_reflexive :
    ∀ (p : ℕ) [Fact p.Prime], ¬ Endorelation.RightQuasiReflexive (fun a b => a.val > b.val : ZMod p → ZMod p → Prop) :=
  fun p _ => Relations.Pair.not_right_quasi_reflexive (two p)

theorem symmetric :
    ∀ (p : ℕ) [Fact p.Prime], ¬ Endorelation.Symmetric (fun a b => a.val > b.val : ZMod p → ZMod p → Prop) :=
  fun p _ => Relations.Pair.not_symmetric (two p)

theorem asymmetric :
    ∀ (p : ℕ) [Fact p.Prime], Endorelation.Asymmetric (fun a b => a.val > b.val : ZMod p → ZMod p → Prop) :=
  fun p _ => Relations.Strict.asymmetric (t p).toStrict

theorem anti_symmetric :
    ∀ (p : ℕ) [Fact p.Prime], Endorelation.AntiSymmetric (fun a b => a.val > b.val : ZMod p → ZMod p → Prop) :=
  fun p _ => Relations.Strict.anti_symmetric (t p).toStrict

theorem anti_asymmetric :
    ∀ (p : ℕ) [Fact p.Prime], Endorelation.AntiAsymmetric (fun a b => a.val > b.val : ZMod p → ZMod p → Prop) :=
  fun p _ => Relations.Strict.anti_asymmetric (t p).toStrict

theorem transitive :
    ∀ (p : ℕ) [Fact p.Prime], Endorelation.Transitive (fun a b => a.val > b.val : ZMod p → ZMod p → Prop) :=
  fun p _ => Relations.Strict.transitive (t p).toStrict

theorem anti_transitive :
    ¬ ∀ (p : ℕ) [Fact p.Prime], Endorelation.AntiTransitive (fun a b => a.val > b.val : ZMod p → ZMod p → Prop) :=
  fun h => Relations.Chain.not_anti_transitive c (h 3)

theorem quasi_transitive :
    ∀ (p : ℕ) [Fact p.Prime], Endorelation.QuasiTransitive (fun a b => a.val > b.val : ZMod p → ZMod p → Prop) :=
  fun p _ => Relations.Strict.quasi_transitive (t p).toStrict

theorem well_founded :
    ∀ (p : ℕ) [Fact p.Prime], Endorelation.WellFounded (fun a b => a.val > b.val : ZMod p → ZMod p → Prop) :=
  fun p _ => Relations.well_founded (PartOrders.remainder_wf' p)

theorem left_total :
    ∀ (p : ℕ) [Fact p.Prime], ¬ Endorelation.LeftTotal (fun a b => a.val > b.val : ZMod p → ZMod p → Prop) :=
  fun p _ => Relations.not_left_total (top p)

theorem left_total_except :
    ∀ (p : ℕ) [Fact p.Prime], Endorelation.Except.LeftTotal (fun a b => a.val > b.val : ZMod p → ZMod p → Prop) 0 :=
  fun p _ => (t p).left_total_except (top p)

theorem right_total :
    ∀ (p : ℕ) [Fact p.Prime], ¬ Endorelation.RightTotal (fun a b => a.val > b.val : ZMod p → ZMod p → Prop) :=
  fun p _ => Relations.not_right_total (bottom p)

theorem right_total_except :
    ∀ (p : ℕ) [Fact p.Prime], Endorelation.Except.RightTotal (fun a b => a.val > b.val : ZMod p → ZMod p → Prop) (-1) :=
  fun p _ => (t p).right_total_except (bottom p)

theorem left_unique :
    ¬ ∀ (p : ℕ) [Fact p.Prime], Endorelation.LeftUnique (fun a b => a.val > b.val : ZMod p → ZMod p → Prop) :=
  fun h => Relations.Chain.not_left_unique c (h 3)

theorem right_unique :
    ¬ ∀ (p : ℕ) [Fact p.Prime], Endorelation.RightUnique (fun a b => a.val > b.val : ZMod p → ZMod p → Prop) :=
  fun h => Relations.Chain.not_right_unique c (h 3)

theorem left_euclidean :
    ∀ (p : ℕ) [Fact p.Prime], ¬ Endorelation.LeftEuclidean (fun a b => a.val > b.val : ZMod p → ZMod p → Prop) :=
  fun p _ => Relations.Pair.not_left_euclidean (two p)

theorem right_euclidean :
    ∀ (p : ℕ) [Fact p.Prime], ¬ Endorelation.RightEuclidean (fun a b => a.val > b.val : ZMod p → ZMod p → Prop) :=
  fun p _ => Relations.Pair.not_right_euclidean (two p)

theorem difunctional :
    ¬ ∀ (p : ℕ) [Fact p.Prime], Endorelation.Difunctional (fun a b => a.val > b.val : ZMod p → ZMod p → Prop) :=
  fun h => Relations.Chain.not_difunctional c (h 3)

theorem dense :
    ∀ (p : ℕ) [Fact p.Prime], ¬ Endorelation.Dense (fun a b => a.val > b.val : ZMod p → ZMod p → Prop) :=
  fun p _ h => PartOrders.remainder_gap p (fun a b k => (h b a k).imp fun _ => And.symm)

theorem comparable :
    ∀ (p : ℕ) [Fact p.Prime], ¬ Endorelation.Comparable (fun a b => a.val > b.val : ZMod p → ZMod p → Prop) :=
  fun p _ => Relations.Strict.not_comparable (t p).toStrict

theorem incomparable :
    ∀ (p : ℕ) [Fact p.Prime], ¬ Endorelation.Incomparable (fun a b => a.val > b.val : ZMod p → ZMod p → Prop) :=
  fun p _ => Relations.Pair.not_incomparable (two p)

theorem has_increasing_pair :
    ∀ (p : ℕ) [Fact p.Prime], ¬ Endorelation.HasIncreasingPair (fun a b => a.val > b.val : ZMod p → ZMod p → Prop) :=
  fun p _ => Relations.Strict.not_has_increasing_pair (t p).toStrict

theorem has_least :
    ∀ (p : ℕ) [Fact p.Prime], ¬ Endorelation.HasLeast (fun a b => a.val > b.val : ZMod p → ZMod p → Prop) :=
  fun p _ => Relations.Strict.not_has_least (t p).toStrict

theorem has_least_except :
    ∀ (p : ℕ) [Fact p.Prime], Endorelation.Except.HasLeast (fun a b => a.val > b.val : ZMod p → ZMod p → Prop) (-1) :=
  fun p _ => (t p).has_least_except (bottom p)

theorem has_greatest :
    ∀ (p : ℕ) [Fact p.Prime], ¬ Endorelation.HasGreatest (fun a b => a.val > b.val : ZMod p → ZMod p → Prop) :=
  fun p _ => Relations.Strict.not_has_greatest (t p).toStrict

theorem has_greatest_except :
    ∀ (p : ℕ) [Fact p.Prime], Endorelation.Except.HasGreatest (fun a b => a.val > b.val : ZMod p → ZMod p → Prop) 0 :=
  fun p _ => (t p).has_greatest_except (top p)

theorem subsets_have_least :
    ∀ (p : ℕ) [Fact p.Prime], ¬ Endorelation.SubsetsHaveLeast (fun a b => a.val > b.val : ZMod p → ZMod p → Prop) :=
  fun p _ => Relations.Strict.not_subsets_have_least (t p).toStrict

theorem cotransitive :
    ∀ (p : ℕ) [Fact p.Prime], Endorelation.Cotransitive (fun a b => a.val > b.val : ZMod p → ZMod p → Prop) :=
  fun p _ => Relations.Total.cotransitive (t p)

theorem complete :
    ∀ (p : ℕ) [Fact p.Prime], Endorelation.Complete (fun a b => a.val > b.val : ZMod p → ZMod p → Prop) :=
  fun p _ => Relations.Total.complete (t p)

theorem transitivity_of_incomparability :
    ∀ (p : ℕ) [Fact p.Prime], Endorelation.TransitivityOfIncomparability (fun a b => a.val > b.val : ZMod p → ZMod p → Prop) :=
  fun p _ => Relations.Total.transitivity_of_incomparability (t p)

theorem trichotomous :
    ∀ (p : ℕ) [Fact p.Prime], Endorelation.Trichotomous (fun a b => a.val > b.val : ZMod p → ZMod p → Prop) :=
  fun p _ => Relations.Total.trichotomous (t p)

theorem ferrers :
    ∀ (p : ℕ) [Fact p.Prime], Endorelation.Ferrers (fun a b => a.val > b.val : ZMod p → ZMod p → Prop) :=
  fun p _ => Relations.Total.ferrers (t p)

theorem semitransitive :
    ∀ (p : ℕ) [Fact p.Prime], Endorelation.Semitransitive (fun a b => a.val > b.val : ZMod p → ZMod p → Prop) :=
  fun p _ => Relations.Total.semitransitive (t p)

theorem upward_directed :
    ∀ (p : ℕ) [Fact p.Prime], ¬ Endorelation.UpwardDirected (fun a b => a.val > b.val : ZMod p → ZMod p → Prop) :=
  fun p _ => Relations.not_upward_directed (top p)

theorem upward_directed_except :
    ∀ (p : ℕ) [Fact p.Prime], Endorelation.Except.UpwardDirected (fun a b => a.val > b.val : ZMod p → ZMod p → Prop) 0 :=
  fun p _ => (t p).upward_directed_except (top p)

theorem downward_directed :
    ∀ (p : ℕ) [Fact p.Prime], ¬ Endorelation.DownwardDirected (fun a b => a.val > b.val : ZMod p → ZMod p → Prop) :=
  fun p _ => Relations.not_downward_directed (bottom p)

theorem downward_directed_except :
    ∀ (p : ℕ) [Fact p.Prime], Endorelation.Except.DownwardDirected (fun a b => a.val > b.val : ZMod p → ZMod p → Prop) (-1) :=
  fun p _ => (t p).downward_directed_except (bottom p)

private instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

theorem many_to_many :
    ¬ ∀ (p : ℕ) [Fact p.Prime], Endorelation.ManyToMany (fun a b => a.val > b.val : ZMod p → ZMod p → Prop) :=
  fun h => (h 2).1 (by unfold Endorelation.LeftUnique; decide)

theorem set_like :
    ∀ (p : ℕ) [Fact p.Prime], Endorelation.SetLike (fun a b => a.val > b.val : ZMod p → ZMod p → Prop) :=
  fun p _ => Endorelation.setLike _

theorem locally_finite :
    ∀ (p : ℕ) [Fact p.Prime], Endorelation.LocallyFinite (fun a b => a.val > b.val : ZMod p → ZMod p → Prop) :=
  fun p _ => Between.finite

theorem homogeneous :
    ¬ ∀ (p : ℕ) [Fact p.Prime], Endorelation.Homogeneous (fun a b => a.val > b.val : ZMod p → ZMod p → Prop) :=
  fun h => Moves.not_of_last (S := ZMod 2) (a := 1) (b := 0) (c := 0) (by decide) (by decide) (h 2)

theorem conversely_well_founded :
    ∀ (p : ℕ) [Fact p.Prime], Endorelation.ConverselyWellFounded (fun a b => a.val > b.val : ZMod p → ZMod p → Prop) :=
  fun p _ => RelationMoves.ends (fun _ _ _ h k => lt_trans k h) fun _ => lt_irrefl _

theorem circular :
    ¬ ∀ (p : ℕ) [Fact p.Prime], Endorelation.Circular (fun a b => a.val > b.val : ZMod p → ZMod p → Prop) :=
  fun h => absurd (@h 3 ⟨Nat.prime_three⟩ 2 1 0 (by decide) (by decide)) (by decide)

end endorelation.fp.gt
