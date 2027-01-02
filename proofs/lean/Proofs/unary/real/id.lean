import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Odbas
import Odbas.FarAway

/-! (ℝ, id) -/

namespace unary.real.id
open Odbas

private theorem two : (0 : ℝ) ≠ 1 := zero_ne_one

theorem well_defined : Unary.WellDefined (id : ℝ → ℝ) := fun _ _ h => h

theorem closed : Unary.Closed (id : ℝ → ℝ) := fun _ => ⟨_, rfl⟩

theorem has_fixed_point : Unary.HasFixedPoint (id : ℝ → ℝ) := ⟨0, rfl⟩

theorem identity : Unary.Identity (id : ℝ → ℝ) := fun _ => rfl

theorem constant : ¬ Unary.Constant (id : ℝ → ℝ) := fun h => two (h _ _)

theorem unipotent : ¬ Unary.Unipotent (id : ℝ → ℝ) := fun h => two (h _ _)

theorem decreasing : ¬ Unary.Decreasing (id : ℝ → ℝ) :=
  fun h => absurd (h 0 1 (by norm_num)) (by norm_num)

theorem strictly_decreasing : ¬ Unary.StrictlyDecreasing (id : ℝ → ℝ) :=
  fun h => absurd (h 0 1 (by norm_num)) (by norm_num)

theorem vertically_asymptotic : ¬ Unary.VerticallyAsymptotic (id : ℝ → ℝ) :=
  FarAway.continuous (by fun_prop)

theorem obliquely_asymptotic : Unary.ObliquelyAsymptotic (id : ℝ → ℝ) :=
  FarAway.line 1 0 (by norm_num) (Set.mem_insert _ _) (.of_forall fun a => by simp)

theorem horizontally_asymptotic : ¬ Unary.HorizontallyAsymptotic (id : ℝ → ℝ) :=
  FarAway.total_h (FarAway.not_horizontal_real
    (FarAway.flees_on FarAway.self (fun n => n) (fun n => n) (FarAway.up fun n => le_rfl) (fun n => rfl) fun n => by simp)
    (FarAway.flees_on FarAway.self (fun n => -n) (fun n => -n) (FarAway.down fun n => le_rfl) (fun n => rfl) fun n => by simp))

end unary.real.id
