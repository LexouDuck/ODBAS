import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.ZMod.Basic
import Odbas.Between
import Odbas.PartOrders

/-! (𝔽ₚ, ≥) -/

namespace endorelation.fp.ge
open Odbas

private instance : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
private instance (p : ℕ) [Fact p.Prime] : Fact (1 < p) := ⟨(Fact.out : p.Prime).one_lt⟩
private theorem t (p : ℕ) [NeZero p] : Relations.Total (fun a b : ZMod p => b.val < a.val) := (PartOrders.remainders p).flip
private theorem two (p : ℕ) [Fact p.Prime] : Relations.Pair (fun a b : ZMod p => b.val < a.val) := (PartOrders.remainder_pair p).flip
private theorem top (p : ℕ) [NeZero p] (a : ZMod p) : ¬ a.val < (0 : ZMod p).val := PartOrders.remainder_bottom p a
private theorem bottom (p : ℕ) [NeZero p] (a : ZMod p) : ¬ (-1 : ZMod p).val < a.val := PartOrders.remainder_top p a

theorem universal :
    ∀ (p : ℕ) [Fact p.Prime], ¬ Endorelation.Universal (fun a b => a.val ≥ b.val : ZMod p → ZMod p → Prop) :=
  fun p _ => Relations.Pair.Weak.not_universal (PartOrders.remainder_ge p) (two p)

theorem empty :
    ∀ (p : ℕ) [Fact p.Prime], ¬ Endorelation.Empty (fun a b => a.val ≥ b.val : ZMod p → ZMod p → Prop) :=
  fun p _ => Relations.Strict.Weak.not_empty (PartOrders.remainder_ge p) (t p).toStrict

theorem identity :
    ∀ (p : ℕ) [Fact p.Prime], ¬ Endorelation.Identity (fun a b => a.val ≥ b.val : ZMod p → ZMod p → Prop) :=
  fun p _ => Relations.Pair.Weak.not_identity (PartOrders.remainder_ge p) (two p)

theorem anti_identity :
    ∀ (p : ℕ) [Fact p.Prime], ¬ Endorelation.AntiIdentity (fun a b => a.val ≥ b.val : ZMod p → ZMod p → Prop) :=
  fun p _ => Relations.Strict.Weak.not_anti_identity (PartOrders.remainder_ge p) (t p).toStrict

theorem reflexive :
    ∀ (p : ℕ) [Fact p.Prime], Endorelation.Reflexive (fun a b => a.val ≥ b.val : ZMod p → ZMod p → Prop) :=
  fun p _ => Relations.Strict.Weak.reflexive (PartOrders.remainder_ge p) (t p).toStrict

theorem anti_reflexive :
    ∀ (p : ℕ) [Fact p.Prime], ¬ Endorelation.AntiReflexive (fun a b => a.val ≥ b.val : ZMod p → ZMod p → Prop) :=
  fun p _ => Relations.Strict.Weak.not_anti_reflexive (PartOrders.remainder_ge p) (t p).toStrict

theorem coreflexive :
    ∀ (p : ℕ) [Fact p.Prime], ¬ Endorelation.Coreflexive (fun a b => a.val ≥ b.val : ZMod p → ZMod p → Prop) :=
  fun p _ => Relations.Pair.Weak.not_coreflexive (PartOrders.remainder_ge p) (two p)

theorem anti_coreflexive :
    ∀ (p : ℕ) [Fact p.Prime], ¬ Endorelation.AntiCoreflexive (fun a b => a.val ≥ b.val : ZMod p → ZMod p → Prop) :=
  fun p _ => Relations.Strict.Weak.not_anti_coreflexive (PartOrders.remainder_ge p) (t p).toStrict

theorem left_quasi_reflexive :
    ∀ (p : ℕ) [Fact p.Prime], Endorelation.LeftQuasiReflexive (fun a b => a.val ≥ b.val : ZMod p → ZMod p → Prop) :=
  fun p _ => Relations.Strict.Weak.left_quasi_reflexive (PartOrders.remainder_ge p) (t p).toStrict

theorem right_quasi_reflexive :
    ∀ (p : ℕ) [Fact p.Prime], Endorelation.RightQuasiReflexive (fun a b => a.val ≥ b.val : ZMod p → ZMod p → Prop) :=
  fun p _ => Relations.Strict.Weak.right_quasi_reflexive (PartOrders.remainder_ge p) (t p).toStrict

theorem symmetric :
    ∀ (p : ℕ) [Fact p.Prime], ¬ Endorelation.Symmetric (fun a b => a.val ≥ b.val : ZMod p → ZMod p → Prop) :=
  fun p _ => Relations.Pair.Weak.not_symmetric (PartOrders.remainder_ge p) (two p)

theorem asymmetric :
    ∀ (p : ℕ) [Fact p.Prime], ¬ Endorelation.Asymmetric (fun a b => a.val ≥ b.val : ZMod p → ZMod p → Prop) :=
  fun p _ => Relations.Strict.Weak.not_asymmetric (PartOrders.remainder_ge p) (t p).toStrict

theorem anti_symmetric :
    ∀ (p : ℕ) [Fact p.Prime], Endorelation.AntiSymmetric (fun a b => a.val ≥ b.val : ZMod p → ZMod p → Prop) :=
  fun p _ => Relations.Strict.Weak.anti_symmetric (PartOrders.remainder_ge p) (t p).toStrict

theorem anti_asymmetric :
    ∀ (p : ℕ) [Fact p.Prime], ¬ Endorelation.AntiAsymmetric (fun a b => a.val ≥ b.val : ZMod p → ZMod p → Prop) :=
  fun p _ => Relations.Strict.Weak.not_anti_asymmetric (PartOrders.remainder_ge p) (t p).toStrict

theorem transitive :
    ∀ (p : ℕ) [Fact p.Prime], Endorelation.Transitive (fun a b => a.val ≥ b.val : ZMod p → ZMod p → Prop) :=
  fun p _ => Relations.Strict.Weak.transitive (PartOrders.remainder_ge p) (t p).toStrict

theorem anti_transitive :
    ∀ (p : ℕ) [Fact p.Prime], ¬ Endorelation.AntiTransitive (fun a b => a.val ≥ b.val : ZMod p → ZMod p → Prop) :=
  fun p _ => Relations.Strict.Weak.not_anti_transitive (PartOrders.remainder_ge p) (t p).toStrict

theorem quasi_transitive :
    ∀ (p : ℕ) [Fact p.Prime], Endorelation.QuasiTransitive (fun a b => a.val ≥ b.val : ZMod p → ZMod p → Prop) :=
  fun p _ => Relations.Strict.Weak.quasi_transitive (PartOrders.remainder_ge p) (t p).toStrict

theorem well_founded :
    ∀ (p : ℕ) [Fact p.Prime], ¬ Endorelation.WellFounded (fun a b => a.val ≥ b.val : ZMod p → ZMod p → Prop) :=
  fun p _ => Relations.Strict.Weak.not_well_founded (PartOrders.remainder_ge p) (t p).toStrict

theorem left_total :
    ∀ (p : ℕ) [Fact p.Prime], Endorelation.LeftTotal (fun a b => a.val ≥ b.val : ZMod p → ZMod p → Prop) :=
  fun p _ => Relations.Strict.Weak.left_total (PartOrders.remainder_ge p) (t p).toStrict

theorem right_total :
    ∀ (p : ℕ) [Fact p.Prime], Endorelation.RightTotal (fun a b => a.val ≥ b.val : ZMod p → ZMod p → Prop) :=
  fun p _ => Relations.Strict.Weak.right_total (PartOrders.remainder_ge p) (t p).toStrict

theorem left_unique :
    ∀ (p : ℕ) [Fact p.Prime], ¬ Endorelation.LeftUnique (fun a b => a.val ≥ b.val : ZMod p → ZMod p → Prop) :=
  fun p _ => Relations.Pair.Weak.not_left_unique (PartOrders.remainder_ge p) (two p)

theorem right_unique :
    ∀ (p : ℕ) [Fact p.Prime], ¬ Endorelation.RightUnique (fun a b => a.val ≥ b.val : ZMod p → ZMod p → Prop) :=
  fun p _ => Relations.Pair.Weak.not_right_unique (PartOrders.remainder_ge p) (two p)

theorem left_euclidean :
    ∀ (p : ℕ) [Fact p.Prime], ¬ Endorelation.LeftEuclidean (fun a b => a.val ≥ b.val : ZMod p → ZMod p → Prop) :=
  fun p _ => Relations.Pair.Weak.not_left_euclidean (PartOrders.remainder_ge p) (two p)

theorem right_euclidean :
    ∀ (p : ℕ) [Fact p.Prime], ¬ Endorelation.RightEuclidean (fun a b => a.val ≥ b.val : ZMod p → ZMod p → Prop) :=
  fun p _ => Relations.Pair.Weak.not_right_euclidean (PartOrders.remainder_ge p) (two p)

theorem difunctional :
    ∀ (p : ℕ) [Fact p.Prime], ¬ Endorelation.Difunctional (fun a b => a.val ≥ b.val : ZMod p → ZMod p → Prop) :=
  fun p _ => Relations.Pair.Weak.not_difunctional (PartOrders.remainder_ge p) (two p)

theorem dense :
    ∀ (p : ℕ) [Fact p.Prime], Endorelation.Dense (fun a b => a.val ≥ b.val : ZMod p → ZMod p → Prop) :=
  fun p _ => Relations.Strict.Weak.dense (PartOrders.remainder_ge p) (t p).toStrict

theorem comparable :
    ∀ (p : ℕ) [Fact p.Prime], Endorelation.Comparable (fun a b => a.val ≥ b.val : ZMod p → ZMod p → Prop) :=
  fun p _ => Relations.Total.Weak.comparable (PartOrders.remainder_ge p) (t p)

theorem incomparable :
    ∀ (p : ℕ) [Fact p.Prime], ¬ Endorelation.Incomparable (fun a b => a.val ≥ b.val : ZMod p → ZMod p → Prop) :=
  fun p _ => Relations.Strict.Weak.not_incomparable (PartOrders.remainder_ge p) (t p).toStrict

theorem has_increasing_pair :
    ∀ (p : ℕ) [Fact p.Prime], Endorelation.HasIncreasingPair (fun a b => a.val ≥ b.val : ZMod p → ZMod p → Prop) :=
  fun p _ => Relations.has_increasing_pair (PartOrders.remainder_ge p) (t p) (PartOrders.remainder_wf' p)

theorem has_least :
    ∀ (p : ℕ) [Fact p.Prime], Endorelation.HasLeast (fun a b => a.val ≥ b.val : ZMod p → ZMod p → Prop) :=
  fun p _ => Relations.has_least (PartOrders.remainder_ge p) fun _ => (t p).above (bottom p)

theorem has_greatest :
    ∀ (p : ℕ) [Fact p.Prime], Endorelation.HasGreatest (fun a b => a.val ≥ b.val : ZMod p → ZMod p → Prop) :=
  fun p _ => Relations.has_greatest (PartOrders.remainder_ge p) fun _ => (t p).below (top p)

theorem subsets_have_least :
    ∀ (p : ℕ) [Fact p.Prime], Endorelation.SubsetsHaveLeast (fun a b => a.val ≥ b.val : ZMod p → ZMod p → Prop) :=
  fun p _ => Relations.subsets_have_least (PartOrders.remainder_ge p) (t p) (PartOrders.remainder_wf' p)

theorem trichotomous :
    ∀ (p : ℕ) [Fact p.Prime], ¬ Endorelation.Trichotomous (fun a b => a.val ≥ b.val : ZMod p → ZMod p → Prop) :=
  fun p _ => Relations.Strict.Weak.not_trichotomous (PartOrders.remainder_ge p) (t p).toStrict

theorem many_to_many :
    ∀ (p : ℕ) [Fact p.Prime], Endorelation.ManyToMany (fun a b => a.val ≥ b.val : ZMod p → ZMod p → Prop) :=
  fun p _ => ⟨left_unique p, right_unique p⟩

theorem set_like :
    ∀ (p : ℕ) [Fact p.Prime], Endorelation.SetLike (fun a b => a.val ≥ b.val : ZMod p → ZMod p → Prop) :=
  fun p _ => Endorelation.setLike _

theorem locally_finite :
    ∀ (p : ℕ) [Fact p.Prime], Endorelation.LocallyFinite (fun a b => a.val ≥ b.val : ZMod p → ZMod p → Prop) :=
  fun p _ => Between.finite

end endorelation.fp.ge
