import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Odbas
import Odbas.Analysis
import Odbas.FarAway
import Odbas.Steepness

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

theorem anti_identity_except : Unary.Except.AntiIdentity ((- ·) : ℝ → ℝ) 0 :=
  fun _ h e => h (neg_eq_self.mp e)

theorem has_fixed_point : Unary.HasFixedPoint ((- ·) : ℝ → ℝ) := ⟨0, by simp⟩

theorem well_defined : Unary.WellDefined ((- ·) : ℝ → ℝ) := fun _ _ => congrArg _

theorem decreasing : Unary.Decreasing ((- ·) : ℝ → ℝ) := fun _ _ => neg_le_neg

theorem strictly_decreasing : Unary.StrictlyDecreasing ((- ·) : ℝ → ℝ) := fun _ _ => neg_lt_neg

theorem additive : Unary.Additive ((- ·) : ℝ → ℝ) := neg_add

theorem multiplicative : ¬ Unary.Multiplicative ((- ·) : ℝ → ℝ) :=
  fun h => absurd (h 1 1) (by norm_num)

theorem convex : Unary.Convex ((- ·) : ℝ → ℝ) := fun a b t _ => by
  show -(t * a + (1 - t) * b) ≤ t * -a + (1 - t) * -b; linarith

theorem analytic : Unary.Analytic ((- ·) : ℝ → ℝ) := fun _ => analyticAt_id.neg

theorem has_unique_fixed_point : Unary.HasUniqueFixedPoint ((- ·) : ℝ → ℝ) :=
  ⟨0, neg_zero, fun y (h : -y = y) => by linarith⟩

theorem concave : Unary.Concave ((- ·) : ℝ → ℝ) :=
  fun a b t _ => le_of_eq (by ring)

theorem isometry : Unary.Isometry ((- ·) : ℝ → ℝ) :=
  Steepness.isometry fun a b => dist_neg_neg a b

theorem vertically_asymptotic : ¬ Unary.VerticallyAsymptotic ((- ·) : ℝ → ℝ) :=
  FarAway.continuous (by fun_prop)

theorem obliquely_asymptotic : Unary.ObliquelyAsymptotic ((- ·) : ℝ → ℝ) :=
  FarAway.line (-1) 0 (by norm_num) (Set.mem_insert _ _) (.of_forall fun a => by simp)

theorem horizontally_asymptotic : ¬ Unary.HorizontallyAsymptotic ((- ·) : ℝ → ℝ) :=
  FarAway.total_h (FarAway.not_horizontal_real
    (FarAway.flees_on FarAway.self (fun n => n) (fun n => -n) (FarAway.up fun n => le_rfl) (fun n => rfl) fun n => by simp)
    (FarAway.flees_on FarAway.self (fun n => -n) (fun n => n) (FarAway.down fun n => le_rfl) (fun n => neg_neg _) fun n => by simp))

end unary.real.neg
