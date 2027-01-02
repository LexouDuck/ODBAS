import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Odbas
import Odbas.Bounds
import Odbas.FarAway

/-! (ℤ, id) -/

namespace unary.int.id
open Odbas

private theorem two : (0 : Int) ≠ 1 := by decide

theorem well_defined : Unary.WellDefined (id : Int → Int) := fun _ _ h => h

theorem closed : Unary.Closed (id : Int → Int) := fun _ => ⟨_, rfl⟩

theorem has_fixed_point : Unary.HasFixedPoint (id : Int → Int) := ⟨0, rfl⟩

theorem identity : Unary.Identity (id : Int → Int) := fun _ => rfl

theorem constant : ¬ Unary.Constant (id : Int → Int) := fun h => two (h _ _)

theorem unipotent : ¬ Unary.Unipotent (id : Int → Int) := fun h => two (h _ _)

theorem decreasing : ¬ Unary.Decreasing (id : Int → Int) :=
  fun h => absurd (h 0 1 (by decide)) (by decide)

theorem strictly_decreasing : ¬ Unary.StrictlyDecreasing (id : Int → Int) :=
  fun h => absurd (h 0 1 (by decide)) (by decide)

theorem bounded : ¬ Unary.Bounded (id : Int → Int) :=
  Bounds.of_extensive fun a => Int.le_refl a

theorem vertically_asymptotic : ¬ Unary.VerticallyAsymptotic (id : Int → Int) :=
  FarAway.discrete_total

end unary.int.id
