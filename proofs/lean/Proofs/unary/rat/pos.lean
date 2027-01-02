import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Order.Ring.Rat
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Odbas
import Odbas.FarAway

/-! (ℚ, +…) -/

namespace unary.rat.pos
open Odbas

theorem closed : Unary.Closed (id : ℚ → ℚ) := by (repeat intro); simp
theorem identity : Unary.Identity (id : ℚ → ℚ) := by (repeat intro); simp
theorem anti_identity : ¬ Unary.AntiIdentity (id : ℚ → ℚ) := fun h => absurd (h 0) (by norm_num)
theorem constant : ¬ Unary.Constant (id : ℚ → ℚ) := fun h => absurd (h 0 1) (by norm_num)
theorem involutive : Unary.Involutive (id : ℚ → ℚ) := by (repeat intro); simp
theorem idempotent : Unary.Idempotent (id : ℚ → ℚ) := by (repeat intro); simp
theorem unipotent : ¬ Unary.Unipotent (id : ℚ → ℚ) := fun h => absurd (h 0 1) (by norm_num)
theorem surjective : Unary.Surjective (id : ℚ → ℚ) := by (repeat intro); simp
theorem decreasing : ¬ Unary.Decreasing (id : ℚ → ℚ) := fun h => absurd (h 0 1) (by norm_num)
theorem strictly_decreasing : ¬ Unary.StrictlyDecreasing (id : ℚ → ℚ) :=
  fun h => absurd (h 0 1) (by norm_num)

theorem has_fixed_point : Unary.HasFixedPoint (id : ℚ → ℚ) := ⟨0, by simp⟩

theorem well_defined : Unary.WellDefined (id : ℚ → ℚ) := fun _ _ => congrArg _

theorem increasing : Unary.Increasing (id : ℚ → ℚ) := fun _ _ h => h

theorem strictly_increasing : Unary.StrictlyIncreasing (id : ℚ → ℚ) := fun _ _ h => h

theorem vertically_asymptotic : ¬ Unary.VerticallyAsymptotic (id : ℚ → ℚ) :=
  FarAway.continuous (by fun_prop)

theorem obliquely_asymptotic : Unary.ObliquelyAsymptotic (id : ℚ → ℚ) :=
  FarAway.line 1 0 (by norm_num) (Set.mem_insert _ _) (.of_forall fun a => by simp)

theorem horizontally_asymptotic : ¬ Unary.HorizontallyAsymptotic (id : ℚ → ℚ) :=
  FarAway.total_h (FarAway.not_horizontal_rat
    (FarAway.flees_on FarAway.rat (fun n => n) (fun n => n) (FarAway.up fun n => le_rfl) (fun n => rfl) fun n => by simp)
    (FarAway.flees_on FarAway.rat (fun n => -n) (fun n => -n) (FarAway.down fun n => le_rfl) (fun n => rfl) fun n => by simp))

end unary.rat.pos
