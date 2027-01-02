import Odbas
import Odbas.Lists

/-! (𝔹, ⋀) -/

namespace nary.bool.and
open Odbas

private theorem folds : Lists.Folds List.and Bool.and true :=
  ⟨rfl, fun _ _ => rfl, by decide, by decide, by decide⟩

theorem closed : Nary.Closed (List.and : List Bool → Bool) := Lists.closed folds

theorem well_defined : Nary.WellDefined (List.and : List Bool → Bool) := Lists.wellDefined folds

theorem associative : Nary.Associative (List.and : List Bool → Bool) := Lists.associative folds

theorem commutative : Nary.Commutative (List.and : List Bool → Bool) := Lists.commutative folds

theorem unital : Nary.Unital (List.and : List Bool → Bool) := Lists.unital folds

theorem absorbant : Nary.Absorbant (List.and : List Bool → Bool) :=
  Lists.absorbant folds (z := false) (by decide)

theorem idempotent : Nary.Idempotent (List.and : List Bool → Bool) :=
  Lists.idempotent folds (by decide)

theorem cancellative : ¬ Nary.Cancellative (List.and : List Bool → Bool) :=
  Lists.not_cancellative folds (a := false) (b := false) (c := true) rfl (by decide)

theorem inversible : ¬ Nary.Inversible (List.and : List Bool → Bool) :=
  Lists.not_inversible folds (a := false) (by decide)

theorem anticommutative : ¬ Nary.Anticommutative (List.and : List Bool → Bool) :=
  Lists.not_anticommutative folds (a := false) (b := false) (by decide)

theorem near_unanimity : ¬ Nary.NearUnanimity (List.and : List Bool → Bool) :=
  Lists.not_nearUnanimity folds (a := true) (b := false) (by decide)

theorem malcev : ¬ Nary.Malcev (List.and : List Bool → Bool) :=
  Lists.not_malcev folds (a := false) (b := true) (by decide)

theorem conical : Nary.Conical (List.and : List Bool → Bool) :=
  Lists.conical folds (by decide)

theorem conservative : Nary.Conservative (List.and : List Bool → Bool) :=
  Lists.conservative folds (by decide)

end nary.bool.and
