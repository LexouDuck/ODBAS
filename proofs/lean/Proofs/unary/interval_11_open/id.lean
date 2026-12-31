import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Odbas

/-! (]-1;1[, id) -/

namespace unary.interval_11_open.id
open Odbas

private theorem two : (⟨0, by norm_num⟩ : {x : ℝ // -1 < x ∧ x < 1}) ≠ ⟨1 / 2, by norm_num⟩ :=
  fun h => by simpa using congrArg Subtype.val h

theorem well_defined :
    Unary.WellDefined (id : {x : ℝ // -1 < x ∧ x < 1} → {x : ℝ // -1 < x ∧ x < 1}) :=
  fun _ _ h => h

theorem closed :
    Unary.Closed (id : {x : ℝ // -1 < x ∧ x < 1} → {x : ℝ // -1 < x ∧ x < 1}) :=
  fun _ => ⟨_, rfl⟩

theorem has_fixed_point :
    Unary.HasFixedPoint (id : {x : ℝ // -1 < x ∧ x < 1} → {x : ℝ // -1 < x ∧ x < 1}) :=
  ⟨⟨0, by norm_num⟩, rfl⟩

theorem identity :
    Unary.Identity (id : {x : ℝ // -1 < x ∧ x < 1} → {x : ℝ // -1 < x ∧ x < 1}) :=
  fun _ => rfl

theorem constant :
    ¬ Unary.Constant (id : {x : ℝ // -1 < x ∧ x < 1} → {x : ℝ // -1 < x ∧ x < 1}) :=
  fun h => two (h _ _)

theorem unipotent :
    ¬ Unary.Unipotent (id : {x : ℝ // -1 < x ∧ x < 1} → {x : ℝ // -1 < x ∧ x < 1}) :=
  fun h => two (h _ _)

end unary.interval_11_open.id
