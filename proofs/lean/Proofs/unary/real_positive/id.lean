import Mathlib.Algebra.Order.Positive.Field
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Odbas

/-! (ℝ⁺*, id) -/

namespace unary.real_positive.id
open Odbas

private theorem two : (⟨1, by norm_num⟩ : {x : ℝ // 0 < x}) ≠ ⟨2, by norm_num⟩ :=
  fun h => by simpa using congrArg Subtype.val h

theorem well_defined : Unary.WellDefined (id : {x : ℝ // 0 < x} → {x : ℝ // 0 < x}) :=
  fun _ _ h => h

theorem closed : Unary.Closed (id : {x : ℝ // 0 < x} → {x : ℝ // 0 < x}) :=
  fun _ => ⟨_, rfl⟩

theorem has_fixed_point : Unary.HasFixedPoint (id : {x : ℝ // 0 < x} → {x : ℝ // 0 < x}) :=
  ⟨⟨1, by norm_num⟩, rfl⟩

theorem identity : Unary.Identity (id : {x : ℝ // 0 < x} → {x : ℝ // 0 < x}) :=
  fun _ => rfl

theorem constant : ¬ Unary.Constant (id : {x : ℝ // 0 < x} → {x : ℝ // 0 < x}) :=
  fun h => two (h _ _)

theorem unipotent : ¬ Unary.Unipotent (id : {x : ℝ // 0 < x} → {x : ℝ // 0 < x}) :=
  fun h => two (h _ _)

end unary.real_positive.id
