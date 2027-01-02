import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Topology.Instances.Int
import Mathlib.Topology.Order.Basic
import Odbas
import Odbas.Analysis
import Odbas.Bounds
import Odbas.FarAway
import Odbas.Steepness

/-! (ℕ, S) -/

namespace unary.nat.succ
open Odbas Odbas.Unary

theorem closed : Closed Nat.succ := by intros; grind
theorem has_fixed_point : ¬ HasFixedPoint Nat.succ := by grind
theorem identity : ¬ Identity Nat.succ := by grind
theorem anti_identity : AntiIdentity Nat.succ := by intros; grind
theorem involutive : ¬ Involutive Nat.succ := by grind
theorem idempotent : ¬ Idempotent Nat.succ := by grind
theorem unipotent : ¬ Unipotent Nat.succ := fun h => absurd (h 0 1) (by decide)
theorem well_defined : WellDefined Nat.succ := by intros; grind
theorem injective : Injective Nat.succ := by intros; grind
theorem increasing : Increasing Nat.succ := by intros; grind
theorem strictly_increasing : StrictlyIncreasing Nat.succ := by intros; grind
theorem decreasing : ¬ Decreasing Nat.succ := fun h => absurd (h 0 1) (by decide)
theorem strictly_decreasing : ¬ StrictlyDecreasing Nat.succ := fun h => absurd (h 0 1) (by decide)
theorem constant : ¬ Constant Nat.succ := fun h => absurd (h 0 1) (by decide)

theorem multiplicative : ¬ Unary.Multiplicative Nat.succ := fun h => absurd (h 1 1) (by decide)

theorem subadditive : Unary.Subadditive Nat.succ :=
  fun a b => by show a + b + 1 ≤ a + 1 + (b + 1); omega

theorem continuous : Unary.Continuous Nat.succ := continuous_of_discreteTopology

theorem surjective : ¬ Unary.Surjective Nat.succ := fun h => (h 0).elim fun _ e => nomatch e

theorem surjective_except : Unary.Except.Surjective Nat.succ 0 := fun a h => ⟨a - 1, by omega⟩

theorem potent : ¬ Unary.Potent Nat.succ := fun h => by
  have up : ∀ n, Unary.power Nat.succ 0 n = n := fun n => by
    induction n with
    | zero => rfl
    | succ n ih => exact congrArg Nat.succ ih
  obtain ⟨n, hn⟩ := h 0
  rw [up] at hn; omega

-- Not proved here, though the rules may settle it: surjective

theorem exponential : ¬ Unary.Exponential Nat.succ :=
  fun h => absurd (h 1 1) (by decide)

theorem extensive : Unary.Extensive Nat.succ :=
  fun a => Nat.le_succ a

theorem bounded : ¬ Unary.Bounded Nat.succ :=
  Bounds.of_extensive extensive

theorem isometry : Unary.Isometry Nat.succ :=
  Steepness.isometry fun a b => by simp [Nat.dist_eq]

theorem vertically_asymptotic : ¬ Unary.VerticallyAsymptotic Nat.succ :=
  FarAway.discrete_total

theorem obliquely_asymptotic : Unary.ObliquelyAsymptotic Nat.succ :=
  FarAway.line 1 1 one_ne_zero (Set.mem_singleton _) (.of_forall fun a => by simp)

theorem horizontally_asymptotic : ¬ Unary.HorizontallyAsymptotic Nat.succ :=
  FarAway.total_h (FarAway.not_horizontal_nat (FarAway.flees_on FarAway.nat (fun n => n) (fun n => n + 1) (FarAway.up fun n => le_rfl) (fun n => rfl) fun n => by rw [Real.norm_natCast]; exact_mod_cast n.le_succ))

end unary.nat.succ
