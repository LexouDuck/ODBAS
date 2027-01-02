import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Topology.Instances.Int
import Mathlib.Topology.Order.Basic
import Odbas
import Odbas.Analysis
import Odbas.Bounds
import Odbas.FarAway
import Odbas.Steepness

/-! (ℤ, −…) -/

namespace unary.int.neg
open Odbas Odbas.Unary

theorem closed : Closed Int.neg := fun _ => ⟨_, rfl⟩
theorem identity : ¬ Identity Int.neg := fun h => absurd (h 1) (by decide)
theorem anti_identity : ¬ AntiIdentity Int.neg := fun h => absurd (h 0) (by decide)
theorem involutive : Involutive Int.neg := by intros; grind
theorem idempotent : ¬ Idempotent Int.neg := fun h => absurd (h 1) (by decide)
theorem unipotent : ¬ Unipotent Int.neg := fun h => absurd (h 0 1) (by decide)
theorem well_defined : WellDefined Int.neg := by intros; grind
theorem injective : Injective Int.neg := by intros; grind
theorem increasing : ¬ Increasing Int.neg := fun h => absurd (h 0 1) (by decide)
theorem strictly_increasing : ¬ StrictlyIncreasing Int.neg := fun h => absurd (h 0 1) (by decide)
theorem decreasing : Decreasing Int.neg := by intros; grind
theorem strictly_decreasing : StrictlyDecreasing Int.neg := by intros; grind

theorem anti_identity_except : Unary.Except.AntiIdentity Int.neg 0 :=
  fun a h e => h (by change -a = a at e; omega)

theorem has_fixed_point : HasFixedPoint Int.neg := ⟨0, rfl⟩
theorem constant : ¬ Constant Int.neg := fun h => absurd (h 0 1) (by decide)

theorem additive : Unary.Additive Int.neg := fun _ _ => Int.neg_add

theorem multiplicative : ¬ Unary.Multiplicative Int.neg := fun h => absurd (h 1 1) (by decide)

theorem continuous : Unary.Continuous Int.neg := continuous_of_discreteTopology

-- Not proved here, though the rules may settle it: surjective

theorem has_unique_fixed_point : Unary.HasUniqueFixedPoint Int.neg :=
  ⟨0, neg_zero, fun y h => by have h : -y = y := h; omega⟩

theorem bounded : ¬ Unary.Bounded Int.neg :=
  Bounds.of_surjective fun b => ⟨-b, Int.neg_neg b⟩

theorem isometry : Unary.Isometry Int.neg :=
  Steepness.isometry fun a b => dist_neg_neg a b

theorem vertically_asymptotic : ¬ Unary.VerticallyAsymptotic Int.neg :=
  FarAway.discrete_total

theorem obliquely_asymptotic : Unary.ObliquelyAsymptotic Int.neg :=
  FarAway.line (-1) 0 (by decide) (Set.mem_insert _ _) (.of_forall fun a => by show -a = -1 * a + 0; omega)

theorem horizontally_asymptotic : ¬ Unary.HorizontallyAsymptotic Int.neg :=
  FarAway.total_h (FarAway.not_horizontal_int
    (FarAway.flees_on FarAway.int (fun n => n) (fun n => -n) (FarAway.up fun n => le_rfl) (fun n => rfl) fun n => by simp only [Int.cast_neg, Int.cast_pow, Int.cast_mul, Int.cast_natCast, Int.cast_ofNat, norm_neg, norm_pow, norm_mul, Real.norm_natCast, Real.norm_ofNat]; exact_mod_cast le_rfl)
    (FarAway.flees_on FarAway.int (fun n => -n) (fun n => n) (FarAway.down fun n => le_rfl) (fun n => neg_neg _) fun n => by simp only [Int.cast_neg, Int.cast_pow, Int.cast_mul, Int.cast_natCast, Int.cast_ofNat, norm_neg, norm_pow, norm_mul, Real.norm_natCast, Real.norm_ofNat]; exact_mod_cast le_rfl))

end unary.int.neg
