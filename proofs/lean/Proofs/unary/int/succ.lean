import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Topology.Instances.Int
import Mathlib.Topology.Order.Basic
import Odbas
import Odbas.Analysis
import Odbas.Bounds
import Odbas.FarAway
import Odbas.Steepness

/-! (ℤ, S) -/

namespace unary.int.succ
open Odbas Odbas.Unary

theorem closed : Closed ((· + 1) : Int → Int) := fun _ => ⟨_, rfl⟩
theorem has_fixed_point : ¬ HasFixedPoint ((· + 1) : Int → Int) := by grind
theorem identity : ¬ Identity ((· + 1) : Int → Int) := by grind
theorem anti_identity : AntiIdentity ((· + 1) : Int → Int) := by intros; grind
theorem involutive : ¬ Involutive ((· + 1) : Int → Int) := by grind
theorem idempotent : ¬ Idempotent ((· + 1) : Int → Int) := by grind
theorem unipotent : ¬ Unipotent ((· + 1) : Int → Int) := fun h => absurd (h 0 1) (by decide)
theorem well_defined : WellDefined ((· + 1) : Int → Int) := by intros; grind
theorem injective : Injective ((· + 1) : Int → Int) := by intros; grind
theorem increasing : Increasing ((· + 1) : Int → Int) := by intros; grind
theorem strictly_increasing : StrictlyIncreasing ((· + 1) : Int → Int) := by intros; grind
theorem decreasing : ¬ Decreasing ((· + 1) : Int → Int) := fun h => absurd (h 0 1) (by decide)
theorem strictly_decreasing : ¬ StrictlyDecreasing ((· + 1) : Int → Int) :=
  fun h => absurd (h 0 1) (by decide)

theorem surjective : Surjective ((· + 1) : Int → Int) := fun a => ⟨a - 1, Int.sub_add_cancel a 1⟩
theorem constant : ¬ Constant ((· + 1) : Int → Int) := fun h => absurd (h 0 1) (by decide)

theorem multiplicative : ¬ Unary.Multiplicative ((· + 1) : Int → Int) :=
  fun h => absurd (h 1 1) (by decide)

theorem subadditive : Unary.Subadditive ((· + 1) : Int → Int) :=
  fun a b => by show a + b + 1 ≤ a + 1 + (b + 1); omega

theorem continuous : Unary.Continuous ((· + 1) : Int → Int) := continuous_of_discreteTopology

theorem potent : ¬ Unary.Potent ((· + 1) : Int → Int) := fun h => by
  have up : ∀ n : Nat, Unary.power (· + 1 : Int → Int) 0 n = n := fun n => by
    induction n with
    | zero => rfl
    | succ n ih => exact congrArg (· + 1) ih
  obtain ⟨n, hn⟩ := h 0
  rw [up] at hn
  have hn : ((n + 2 : Nat) : Int) = 0 + 1 := hn
  omega

theorem exponential : ¬ Unary.Exponential ((· + 1) : Int → Int) :=
  fun h => absurd (h 1 1) (by decide)

theorem extensive : Unary.Extensive ((· + 1) : Int → Int) :=
  fun a => by show a ≤ a + 1; omega

theorem bounded : ¬ Unary.Bounded ((· + 1) : Int → Int) :=
  Bounds.of_surjective surjective

theorem isometry : Unary.Isometry ((· + 1) : Int → Int) :=
  Steepness.isometry fun a b => by simp [Int.dist_eq]

theorem vertically_asymptotic : ¬ Unary.VerticallyAsymptotic ((· + 1) : Int → Int) :=
  FarAway.discrete_total

theorem obliquely_asymptotic : Unary.ObliquelyAsymptotic ((· + 1) : Int → Int) :=
  FarAway.line 1 1 (by decide) (Set.mem_insert _ _) (.of_forall fun a => by simp)

theorem horizontally_asymptotic : ¬ Unary.HorizontallyAsymptotic ((· + 1) : Int → Int) :=
  FarAway.total_h (FarAway.not_horizontal_int
    (FarAway.flees_on FarAway.int (fun n => n) (fun n => n + 1) (FarAway.up fun n => le_rfl) (fun n => rfl) fun n => by
      rw [Int.cast_add, Int.cast_natCast, Int.cast_one, Real.norm_of_nonneg (by positivity)]; linarith)
    (FarAway.flees_on FarAway.int (fun n => -n - 1) (fun n => -n) (FarAway.down fun n => by omega) (fun n => sub_add_cancel _ _) fun n => by simp only [Int.cast_neg, Int.cast_pow, Int.cast_mul, Int.cast_natCast, Int.cast_ofNat, norm_neg, norm_pow, norm_mul, Real.norm_natCast, Real.norm_ofNat]; exact_mod_cast le_rfl))

end unary.int.succ
