import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Order.Ring.Rat
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Odbas

/-! (ℚ, −…) -/

namespace unary.rat.neg
open Odbas

theorem closed : Unary.Closed ((- ·) : ℚ → ℚ) := by (repeat intro); simp
theorem identity : ¬ Unary.Identity ((- ·) : ℚ → ℚ) := fun h => absurd (h 1) (by norm_num)
theorem anti_identity : ¬ Unary.AntiIdentity ((- ·) : ℚ → ℚ) :=
  fun h => absurd (h 0) (by norm_num)
theorem constant : ¬ Unary.Constant ((- ·) : ℚ → ℚ) := fun h => absurd (h 0 1) (by norm_num)
theorem involutive : Unary.Involutive ((- ·) : ℚ → ℚ) := by (repeat intro); beta_reduce; ring
theorem idempotent : ¬ Unary.Idempotent ((- ·) : ℚ → ℚ) := fun h => absurd (h 1) (by norm_num)
theorem unipotent : ¬ Unary.Unipotent ((- ·) : ℚ → ℚ) := fun h => absurd (h 0 1) (by norm_num)
theorem increasing : ¬ Unary.Increasing ((- ·) : ℚ → ℚ) := fun h => absurd (h 0 1) (by norm_num)
theorem strictly_increasing : ¬ Unary.StrictlyIncreasing ((- ·) : ℚ → ℚ) :=
  fun h => absurd (h 0 1) (by norm_num)

theorem has_fixed_point : Unary.HasFixedPoint ((- ·) : ℚ → ℚ) := ⟨0, by simp⟩

theorem well_defined : Unary.WellDefined ((- ·) : ℚ → ℚ) := fun _ _ => congrArg _

theorem decreasing : Unary.Decreasing ((- ·) : ℚ → ℚ) := fun _ _ => neg_le_neg

theorem strictly_decreasing : Unary.StrictlyDecreasing ((- ·) : ℚ → ℚ) := fun _ _ => neg_lt_neg

end unary.rat.neg
