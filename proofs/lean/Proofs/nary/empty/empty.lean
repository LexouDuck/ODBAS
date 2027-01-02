import Odbas.PartialNary

/-! (∅, ∅) -/

namespace nary.empty.empty
open Odbas

theorem closed : PartialNary.Closed (fun _ _ => False : List Empty → Empty → Prop) :=
  fun l h => match l with
  | [] => absurd rfl h

theorem well_defined : PartialNary.WellDefined (fun _ _ => False : List Empty → Empty → Prop) :=
  fun _ _ x => x.elim

theorem associative : PartialNary.Associative (fun _ _ => False : List Empty → Empty → Prop) :=
  fun _ _ _ v => v.elim

theorem flexible : PartialNary.Flexible (fun _ _ => False : List Empty → Empty → Prop) :=
  fun a => a.elim

theorem commutative : PartialNary.Commutative (fun _ _ => False : List Empty → Empty → Prop) :=
  fun _ _ v => v.elim

theorem unital : ¬ PartialNary.Unital (fun _ _ => False : List Empty → Empty → Prop) :=
  fun ⟨e, _⟩ => e.elim

theorem idempotent : PartialNary.Idempotent (fun _ _ => False : List Empty → Empty → Prop) :=
  fun a => a.elim

theorem cancellative : PartialNary.Cancellative (fun _ _ => False : List Empty → Empty → Prop) :=
  fun _ _ a => a.elim

theorem inversible : ¬ PartialNary.Inversible (fun _ _ => False : List Empty → Empty → Prop) :=
  fun ⟨e, _⟩ => e.elim

theorem anticommutative :
    ¬ PartialNary.Anticommutative (fun _ _ => False : List Empty → Empty → Prop) :=
  fun ⟨e, _⟩ => e.elim

theorem absorbant : ¬ PartialNary.Absorbant (fun _ _ => False : List Empty → Empty → Prop) :=
  fun ⟨z, _⟩ => z.elim

theorem divisible : PartialNary.Divisible (fun _ _ => False : List Empty → Empty → Prop) :=
  fun _ _ b => nomatch b

theorem conservative : PartialNary.Conservative (fun _ _ => False : List Empty → Empty → Prop) :=
  fun l h => match l with
  | [] => absurd rfl h
  | a :: _ => a.elim

theorem malcev : PartialNary.Malcev (fun _ _ => False : List Empty → Empty → Prop) :=
  fun a => a.elim

theorem near_unanimity : PartialNary.NearUnanimity (fun _ _ => False : List Empty → Empty → Prop) :=
  fun a => a.elim

end nary.empty.empty
