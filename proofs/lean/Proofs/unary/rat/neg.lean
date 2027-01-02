import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Order.Ring.Rat
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Topology.Instances.Rat
import Odbas
import Odbas.Analysis
import Odbas.FarAway
import Odbas.Steepness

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

theorem anti_identity_except : Unary.Except.AntiIdentity ((- ·) : ℚ → ℚ) 0 :=
  fun _ h e => h (neg_eq_self.mp e)

theorem has_fixed_point : Unary.HasFixedPoint ((- ·) : ℚ → ℚ) := ⟨0, by simp⟩

theorem well_defined : Unary.WellDefined ((- ·) : ℚ → ℚ) := fun _ _ => congrArg _

theorem decreasing : Unary.Decreasing ((- ·) : ℚ → ℚ) := fun _ _ => neg_le_neg

theorem strictly_decreasing : Unary.StrictlyDecreasing ((- ·) : ℚ → ℚ) := fun _ _ => neg_lt_neg

theorem additive : Unary.Additive ((- ·) : ℚ → ℚ) := neg_add

theorem multiplicative : ¬ Unary.Multiplicative ((- ·) : ℚ → ℚ) :=
  fun h => absurd (h 1 1) (by norm_num)

theorem convex : Unary.Convex ((- ·) : ℚ → ℚ) := fun a b t _ => by
  show -(t * a + (1 - t) * b) ≤ t * -a + (1 - t) * -b; linarith

theorem analytic : Unary.Analytic ((- ·) : ℚ → ℚ) := fun _ => analyticAt_id.neg

theorem has_unique_fixed_point : Unary.HasUniqueFixedPoint ((- ·) : ℚ → ℚ) :=
  ⟨0, neg_zero, fun y (h : -y = y) => by linarith⟩

theorem concave : Unary.Concave ((- ·) : ℚ → ℚ) :=
  fun a b t _ => le_of_eq (by ring)

theorem isometry : Unary.Isometry ((- ·) : ℚ → ℚ) :=
  Steepness.isometry fun a b => dist_neg_neg a b

theorem vertically_asymptotic : ¬ Unary.VerticallyAsymptotic ((- ·) : ℚ → ℚ) :=
  FarAway.continuous (by fun_prop)

theorem obliquely_asymptotic : Unary.ObliquelyAsymptotic ((- ·) : ℚ → ℚ) :=
  FarAway.line (-1) 0 (by norm_num) (Set.mem_insert _ _) (.of_forall fun a => by simp)

theorem horizontally_asymptotic : ¬ Unary.HorizontallyAsymptotic ((- ·) : ℚ → ℚ) :=
  FarAway.total_h (FarAway.not_horizontal_rat
    (FarAway.flees_on FarAway.rat (fun n => n) (fun n => -n) (FarAway.up fun n => le_rfl) (fun n => rfl) fun n => by simp)
    (FarAway.flees_on FarAway.rat (fun n => -n) (fun n => n) (FarAway.down fun n => le_rfl) (fun n => neg_neg _) fun n => by simp))

end unary.rat.neg
