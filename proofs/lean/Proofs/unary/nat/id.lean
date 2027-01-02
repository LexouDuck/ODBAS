import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Odbas
import Odbas.Bounds
import Odbas.FarAway

/-! (ℕ, id) -/

namespace unary.nat.id
open Odbas

private theorem two : (0 : Nat) ≠ 1 := by decide

theorem well_defined : Unary.WellDefined (id : Nat → Nat) := fun _ _ h => h

theorem closed : Unary.Closed (id : Nat → Nat) := fun _ => ⟨_, rfl⟩

theorem has_fixed_point : Unary.HasFixedPoint (id : Nat → Nat) := ⟨0, rfl⟩

theorem identity : Unary.Identity (id : Nat → Nat) := fun _ => rfl

theorem constant : ¬ Unary.Constant (id : Nat → Nat) := fun h => two (h _ _)

theorem unipotent : ¬ Unary.Unipotent (id : Nat → Nat) := fun h => two (h _ _)

theorem decreasing : ¬ Unary.Decreasing (id : Nat → Nat) :=
  fun h => absurd (h 0 1 (by decide)) (by decide)

theorem strictly_decreasing : ¬ Unary.StrictlyDecreasing (id : Nat → Nat) :=
  fun h => absurd (h 0 1 (by decide)) (by decide)

theorem bounded : ¬ Unary.Bounded (id : Nat → Nat) :=
  Bounds.of_extensive fun a => Nat.le_refl a

theorem vertically_asymptotic : ¬ Unary.VerticallyAsymptotic (id : Nat → Nat) :=
  FarAway.discrete_total

theorem obliquely_asymptotic : Unary.ObliquelyAsymptotic (id : Nat → Nat) :=
  FarAway.line 1 0 one_ne_zero (Set.mem_singleton _) (.of_forall fun a => by simp)

theorem horizontally_asymptotic : ¬ Unary.HorizontallyAsymptotic (id : Nat → Nat) :=
  FarAway.total_h (FarAway.not_horizontal_nat (FarAway.flees_on FarAway.nat (fun n => n) (fun n => n) (FarAway.up fun n => le_rfl) (fun n => rfl) fun n => (Real.norm_natCast n).ge))

end unary.nat.id
