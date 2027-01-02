import Odbas
import Odbas.Lists

/-! (B₄, ⋁) -/

namespace nary.belnap.or
open Odbas Odbas.Nary

theorem well_defined : WellDefined (List.foldr Odbas.Belnap.or .F) := by intros; grind
theorem closed : Closed (List.foldr Odbas.Belnap.or .F) := by intros; grind
theorem flexible : Flexible (List.foldr Odbas.Belnap.or .F) := by decide
theorem malcev : ¬ Malcev (List.foldr Odbas.Belnap.or .F) := by decide

private theorem folds : Lists.Folds (List.foldr Odbas.Belnap.or .F) Belnap.or .F :=
  Lists.folds (by decide) (by decide) (by decide)

theorem unital : Nary.Unital (List.foldr Odbas.Belnap.or .F) :=
  Lists.unital folds

theorem inversible : ¬ Nary.Inversible (List.foldr Odbas.Belnap.or .F) :=
  Lists.not_inversible folds (a := .B) (by decide)

theorem cancellative : ¬ Nary.Cancellative (List.foldr Odbas.Belnap.or .F) :=
  Lists.not_cancellative folds (a := .T) (b := .F) (c := .T) rfl (by decide)

theorem associative : Nary.Associative (List.foldr Odbas.Belnap.or .F) :=
  Lists.associative folds

theorem commutative : Nary.Commutative (List.foldr Odbas.Belnap.or .F) :=
  Lists.commutative folds

theorem anticommutative : ¬ Nary.Anticommutative (List.foldr Odbas.Belnap.or .F) :=
  Lists.not_anticommutative folds (a := .B) (b := .B) (by decide)

theorem absorbant : Nary.Absorbant (List.foldr Odbas.Belnap.or .F) :=
  Lists.absorbant folds (z := .T) (by decide)

theorem idempotent : Nary.Idempotent (List.foldr Odbas.Belnap.or .F) :=
  Lists.idempotent folds (by decide)

theorem conservative : ¬ Nary.Conservative (List.foldr Odbas.Belnap.or .F) :=
  Lists.not_conservative folds (a := .B) (b := .N) (by decide) (by decide)

theorem conical : Nary.Conical (List.foldr Odbas.Belnap.or .F) :=
  Lists.conical folds (by decide)

theorem near_unanimity : ¬ Nary.NearUnanimity (List.foldr Odbas.Belnap.or .F) :=
  Lists.not_nearUnanimity folds (a := .F) (b := .T) (by decide)

end nary.belnap.or
