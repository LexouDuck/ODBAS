import Odbas
import Odbas.Lists

/-! (𝔹, ⋁) -/

namespace nary.bool.or
open Odbas

private theorem folds : Lists.Folds List.or Bool.or false :=
  ⟨rfl, fun _ _ => rfl, by decide, by decide, by decide⟩

theorem closed : Nary.Closed (List.or : List Bool → Bool) := Lists.closed folds

theorem well_defined : Nary.WellDefined (List.or : List Bool → Bool) := Lists.wellDefined folds

theorem associative : Nary.Associative (List.or : List Bool → Bool) := Lists.associative folds

theorem commutative : Nary.Commutative (List.or : List Bool → Bool) := Lists.commutative folds

theorem unital : Nary.Unital (List.or : List Bool → Bool) := Lists.unital folds

theorem absorbant : Nary.Absorbant (List.or : List Bool → Bool) :=
  Lists.absorbant folds (z := true) (by decide)

theorem idempotent : Nary.Idempotent (List.or : List Bool → Bool) :=
  Lists.idempotent folds (by decide)

theorem cancellative : ¬ Nary.Cancellative (List.or : List Bool → Bool) :=
  Lists.not_cancellative folds (a := true) (b := true) (c := false) rfl (by decide)

theorem inversible : ¬ Nary.Inversible (List.or : List Bool → Bool) :=
  Lists.not_inversible folds (a := true) (by decide)

theorem anticommutative : ¬ Nary.Anticommutative (List.or : List Bool → Bool) :=
  Lists.not_anticommutative folds (a := true) (b := true) (by decide)

theorem near_unanimity : ¬ Nary.NearUnanimity (List.or : List Bool → Bool) :=
  Lists.not_nearUnanimity folds (a := false) (b := true) (by decide)

theorem malcev : ¬ Nary.Malcev (List.or : List Bool → Bool) :=
  Lists.not_malcev folds (a := true) (b := false) (by decide)

theorem conical : Nary.Conical (List.or : List Bool → Bool) :=
  Lists.conical folds (by decide)

theorem conservative : Nary.Conservative (List.or : List Bool → Bool) :=
  Lists.conservative folds (by decide)

end nary.bool.or
