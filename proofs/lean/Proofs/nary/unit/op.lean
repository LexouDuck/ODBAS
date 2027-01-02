import Odbas
import Odbas.Lists

/-! ({∗}, ·) -/

namespace nary.unit.op
open Odbas

private theorem folds : Lists.Folds (fun _ => () : List Unit → Unit) (fun _ _ => ()) () :=
  ⟨rfl, fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ => rfl, fun _ => rfl⟩

theorem closed : Nary.Closed (fun _ => () : List Unit → Unit) := Lists.closed folds

theorem well_defined : Nary.WellDefined (fun _ => () : List Unit → Unit) :=
  Lists.wellDefined folds

theorem associative : Nary.Associative (fun _ => () : List Unit → Unit) := Lists.associative folds

theorem commutative : Nary.Commutative (fun _ => () : List Unit → Unit) := Lists.commutative folds

theorem unital : Nary.Unital (fun _ => () : List Unit → Unit) := Lists.unital folds

theorem cancellative : Nary.Cancellative (fun _ => () : List Unit → Unit) :=
  Lists.cancellative folds (fun _ _ _ _ => rfl)

theorem inversible : Nary.Inversible (fun _ => () : List Unit → Unit) :=
  Lists.inversible folds (fun _ => ⟨(), rfl⟩)

theorem absorbant : Nary.Absorbant (fun _ => () : List Unit → Unit) :=
  Lists.absorbant folds (z := ()) (fun _ => rfl)

theorem idempotent : Nary.Idempotent (fun _ => () : List Unit → Unit) :=
  Lists.idempotent folds (fun _ => rfl)

theorem anticommutative : Nary.Anticommutative (fun _ => () : List Unit → Unit) :=
  ⟨(), Lists.neutral folds, fun _ _ => rfl⟩

theorem conservative : Nary.Conservative (fun _ => () : List Unit → Unit) :=
  fun l h => match l with
  | [] => absurd rfl h
  | _ :: _ => .head _

theorem conical : Nary.Conical (fun _ => () : List Unit → Unit) :=
  Lists.conical folds fun _ _ _ => ⟨rfl, rfl⟩

theorem malcev : Nary.Malcev (fun _ => () : List Unit → Unit) :=
  fun _ _ => ⟨rfl, rfl⟩

theorem near_unanimity : Nary.NearUnanimity (fun _ => () : List Unit → Unit) :=
  fun _ _ _ _ _ => rfl

end nary.unit.op
