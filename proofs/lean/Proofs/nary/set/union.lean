import Odbas.Lists
import Odbas.SetOperations

/-! (Set, ⋃) -/

namespace nary.set.union
open Odbas

private theorem folds : Lists.Folds (fun l => l.foldr (· ∪ ·) ∅ : List ZFSet.{0} → ZFSet.{0}) (· ∪ ·) ∅ :=
  ⟨rfl, fun _ _ => rfl, fun a b c => by ext; simp [or_assoc], fun a b => by ext; simp [or_comm], fun a => by ext; simp⟩

theorem closed : Nary.Closed (fun l => l.foldr (· ∪ ·) ∅ : List ZFSet.{0} → ZFSet.{0}) :=
  Lists.closed folds

theorem well_defined :
    Nary.WellDefined (fun l => l.foldr (· ∪ ·) ∅ : List ZFSet.{0} → ZFSet.{0}) :=
  Lists.wellDefined folds

theorem associative : Nary.Associative (fun l => l.foldr (· ∪ ·) ∅ : List ZFSet.{0} → ZFSet.{0}) :=
  Lists.associative folds

theorem commutative : Nary.Commutative (fun l => l.foldr (· ∪ ·) ∅ : List ZFSet.{0} → ZFSet.{0}) :=
  Lists.commutative folds

theorem unital : Nary.Unital (fun l => l.foldr (· ∪ ·) ∅ : List ZFSet.{0} → ZFSet.{0}) :=
  Lists.unital folds

theorem idempotent : Nary.Idempotent (fun l => l.foldr (· ∪ ·) ∅ : List ZFSet.{0} → ZFSet.{0}) :=
  Lists.idempotent folds (fun a => by ext; simp)

theorem cancellative :
    ¬ Nary.Cancellative (fun l => l.foldr (· ∪ ·) ∅ : List ZFSet.{0} → ZFSet.{0}) :=
  Lists.not_cancellative folds (a := {∅}) (b := ∅) (c := {∅}) (by ext; simp) (fun h => by have := ZFSet.ext_iff.mp h ∅; simp at this)

theorem inversible : ¬ Nary.Inversible (fun l => l.foldr (· ∪ ·) ∅ : List ZFSet.{0} → ZFSet.{0}) :=
  Lists.not_inversible folds (a := {∅}) (fun b h => by have := ZFSet.ext_iff.mp h ∅; simp at this)

theorem anticommutative :
    ¬ Nary.Anticommutative (fun l => l.foldr (· ∪ ·) ∅ : List ZFSet.{0} → ZFSet.{0}) :=
  Lists.not_anticommutative folds (a := {∅}) (b := {∅}) (fun h => by have := ZFSet.ext_iff.mp h ∅; simp at this)

theorem absorbant : ¬ Nary.Absorbant (fun l => l.foldr (· ∪ ·) ∅ : List ZFSet.{0} → ZFSet.{0}) :=
  Lists.not_absorbant folds (fun z => ⟨{z}, fun h => ZFSet.mem_irrefl z (by
  have := (ZFSet.ext_iff.mp h z).mp (by simp); exact this)⟩)

theorem near_unanimity :
    ¬ Nary.NearUnanimity (fun l => l.foldr (· ∪ ·) ∅ : List ZFSet.{0} → ZFSet.{0}) :=
  Lists.not_nearUnanimity folds (a := ∅) (b := {∅}) (fun h => by have := ZFSet.ext_iff.mp h ∅; simp at this)

theorem malcev : ¬ Nary.Malcev (fun l => l.foldr (· ∪ ·) ∅ : List ZFSet.{0} → ZFSet.{0}) :=
  Lists.not_malcev folds (a := {∅}) (b := ∅) (fun h => by have := ZFSet.ext_iff.mp h ∅; simp at this)

theorem conical : Nary.Conical (fun l => l.foldr (· ∪ ·) ∅ : List ZFSet.{0} → ZFSet.{0}) :=
  Lists.conical folds fun a b h => by
  simp only [ZFSet.ext_iff, ZFSet.mem_union, ZFSet.notMem_empty, iff_false, not_or] at h ⊢
  exact ⟨fun x => (h x).1, fun x => (h x).2⟩

theorem conservative : ¬ Nary.Conservative (fun l => l.foldr (· ∪ ·) ∅ : List ZFSet.{0} → ZFSet.{0}) :=
  Lists.not_conservative folds (a := {∅}) (b := {{∅}})
    (fun h => by have := ZFSet.ext_iff.mp h {∅}; simp [Sets.singleton_ne_empty] at this)
    (fun h => by have := ZFSet.ext_iff.mp h ∅; simp [(Sets.singleton_ne_empty _).symm] at this)

end nary.set.union
