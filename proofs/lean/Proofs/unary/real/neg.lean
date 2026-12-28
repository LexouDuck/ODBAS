import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Odbas

/-! (ℝ, −…) -/

namespace unary.real.neg
open Odbas

theorem closed : Unary.Closed ((- ·) : ℝ → ℝ) := by (repeat intro); simp
theorem identity : ¬ Unary.Identity ((- ·) : ℝ → ℝ) := fun h => absurd (h 1) (by norm_num)
theorem anti_identity : ¬ Unary.AntiIdentity ((- ·) : ℝ → ℝ) :=
  fun h => absurd (h 0) (by norm_num)
theorem constant : ¬ Unary.Constant ((- ·) : ℝ → ℝ) := fun h => absurd (h 0 1) (by norm_num)
theorem involutive : Unary.Involutive ((- ·) : ℝ → ℝ) := by (repeat intro); beta_reduce; ring
theorem idempotent : ¬ Unary.Idempotent ((- ·) : ℝ → ℝ) := fun h => absurd (h 1) (by norm_num)
theorem unipotent : ¬ Unary.Unipotent ((- ·) : ℝ → ℝ) := fun h => absurd (h 0 1) (by norm_num)
theorem increasing : ¬ Unary.Increasing ((- ·) : ℝ → ℝ) := fun h => absurd (h 0 1) (by norm_num)
theorem strictly_increasing : ¬ Unary.StrictlyIncreasing ((- ·) : ℝ → ℝ) :=
  fun h => absurd (h 0 1) (by norm_num)

theorem has_fixed_point : Unary.HasFixedPoint ((- ·) : ℝ → ℝ) := ⟨0, by simp⟩

theorem well_defined : Unary.WellDefined ((- ·) : ℝ → ℝ) := fun _ _ => congrArg _

theorem decreasing : Unary.Decreasing ((- ·) : ℝ → ℝ) := fun _ _ => neg_le_neg

theorem strictly_decreasing : Unary.StrictlyDecreasing ((- ·) : ℝ → ℝ) := fun _ _ => neg_lt_neg

end unary.real.neg
