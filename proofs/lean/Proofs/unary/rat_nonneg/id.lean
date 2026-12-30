import Mathlib.Algebra.Order.Ring.Rat
import Mathlib.Tactic.NormNum
import Odbas

/-! (ℚ⁺, id) -/

namespace unary.rat_nonneg.id
open Odbas

private theorem two : (⟨0, by norm_num⟩ : {x : ℚ // 0 ≤ x}) ≠ ⟨1, by norm_num⟩ :=
  fun h => by simpa using congrArg Subtype.val h

theorem well_defined : Unary.WellDefined (id : {x : ℚ // 0 ≤ x} → {x : ℚ // 0 ≤ x}) :=
  fun _ _ h => h

theorem closed : Unary.Closed (id : {x : ℚ // 0 ≤ x} → {x : ℚ // 0 ≤ x}) :=
  fun _ => ⟨_, rfl⟩

theorem has_fixed_point : Unary.HasFixedPoint (id : {x : ℚ // 0 ≤ x} → {x : ℚ // 0 ≤ x}) :=
  ⟨⟨0, by norm_num⟩, rfl⟩

theorem identity : Unary.Identity (id : {x : ℚ // 0 ≤ x} → {x : ℚ // 0 ≤ x}) :=
  fun _ => rfl

theorem constant : ¬ Unary.Constant (id : {x : ℚ // 0 ≤ x} → {x : ℚ // 0 ≤ x}) :=
  fun h => two (h _ _)

theorem unipotent : ¬ Unary.Unipotent (id : {x : ℚ // 0 ≤ x} → {x : ℚ // 0 ≤ x}) :=
  fun h => two (h _ _)

end unary.rat_nonneg.id
