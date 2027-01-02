import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Odbas
import Odbas.FarAway

/-! (ℝ, +…) -/

namespace unary.real.pos
open Odbas

theorem closed : Unary.Closed (id : ℝ → ℝ) := by (repeat intro); simp
theorem identity : Unary.Identity (id : ℝ → ℝ) := by (repeat intro); simp
theorem anti_identity : ¬ Unary.AntiIdentity (id : ℝ → ℝ) := fun h => absurd (h 0) (by norm_num)
theorem constant : ¬ Unary.Constant (id : ℝ → ℝ) := fun h => absurd (h 0 1) (by norm_num)
theorem involutive : Unary.Involutive (id : ℝ → ℝ) := by (repeat intro); simp
theorem idempotent : Unary.Idempotent (id : ℝ → ℝ) := by (repeat intro); simp
theorem unipotent : ¬ Unary.Unipotent (id : ℝ → ℝ) := fun h => absurd (h 0 1) (by norm_num)
theorem surjective : Unary.Surjective (id : ℝ → ℝ) := by (repeat intro); simp
theorem decreasing : ¬ Unary.Decreasing (id : ℝ → ℝ) := fun h => absurd (h 0 1) (by norm_num)
theorem strictly_decreasing : ¬ Unary.StrictlyDecreasing (id : ℝ → ℝ) :=
  fun h => absurd (h 0 1) (by norm_num)

theorem has_fixed_point : Unary.HasFixedPoint (id : ℝ → ℝ) := ⟨0, by simp⟩

theorem well_defined : Unary.WellDefined (id : ℝ → ℝ) := fun _ _ => congrArg _

theorem increasing : Unary.Increasing (id : ℝ → ℝ) := fun _ _ h => h

theorem strictly_increasing : Unary.StrictlyIncreasing (id : ℝ → ℝ) := fun _ _ h => h

theorem vertically_asymptotic : ¬ Unary.VerticallyAsymptotic (id : ℝ → ℝ) :=
  FarAway.continuous (by fun_prop)

theorem obliquely_asymptotic : Unary.ObliquelyAsymptotic (id : ℝ → ℝ) :=
  FarAway.line 1 0 (by norm_num) (Set.mem_insert _ _) (.of_forall fun a => by simp)

theorem horizontally_asymptotic : ¬ Unary.HorizontallyAsymptotic (id : ℝ → ℝ) :=
  FarAway.total_h (FarAway.not_horizontal_real
    (FarAway.flees_on FarAway.self (fun n => n) (fun n => n) (FarAway.up fun n => le_rfl) (fun n => rfl) fun n => by simp)
    (FarAway.flees_on FarAway.self (fun n => -n) (fun n => -n) (FarAway.down fun n => le_rfl) (fun n => rfl) fun n => by simp))

end unary.real.pos
