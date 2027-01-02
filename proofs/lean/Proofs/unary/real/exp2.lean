import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Odbas.Analysis
import Odbas.Climbing
import Odbas.Exponentials
import Odbas.RealAsymptotes
import Odbas.RealExponentials
import Odbas.Slopes
import Odbas.Steepness

/-! (ℝ, 2^{…}) -/

namespace unary.real.exp2
open Odbas Odbas.Climbing

private theorem e : Exponential (fun a x : ℝ => 2 ^ a = x) 2 := Exponential.real le_rfl
private theorem climbs : StrictMono (fun a => 2 ^ a : ℝ → ℝ) := fun _ _ => Real.rpow_lt_rpow_of_exponent_lt one_lt_two
private theorem above (a : ℝ) : a < 2 ^ a := Exponential.lt_rpow le_rfl _

theorem well_defined : Unary.WellDefined (fun a => 2 ^ a : ℝ → ℝ) := fun _ _ h => by rw [h]

theorem closed : Unary.Closed (fun a => 2 ^ a : ℝ → ℝ) := fun _ => ⟨_, rfl⟩

theorem identity : ¬ Unary.Identity (fun a => 2 ^ a : ℝ → ℝ) := fun h => (above 0).ne' (h 0)

theorem involutive : ¬ Unary.Involutive (fun a => 2 ^ a : ℝ → ℝ) :=
  not_involutive climbs (above 0).ne'

theorem idempotent : ¬ Unary.Idempotent (fun a => 2 ^ a : ℝ → ℝ) :=
  not_idempotent climbs (above 0).ne'

theorem potent : ¬ Unary.Potent (fun a => 2 ^ a : ℝ → ℝ) := not_potent climbs (above 0).ne'

theorem constant : ¬ Unary.Constant (fun a => 2 ^ a : ℝ → ℝ) := not_constant climbs zero_lt_one

theorem unipotent : ¬ Unary.Unipotent (fun a => 2 ^ a : ℝ → ℝ) := not_unipotent climbs zero_lt_one

theorem injective : Unary.Injective (fun a => 2 ^ a : ℝ → ℝ) := Climbing.injective climbs

theorem increasing : Unary.Increasing (fun a => 2 ^ a : ℝ → ℝ) := Climbing.increasing climbs

theorem strictly_increasing : Unary.StrictlyIncreasing (fun a => 2 ^ a : ℝ → ℝ) :=
  Climbing.strictlyIncreasing climbs

theorem decreasing : ¬ Unary.Decreasing (fun a => 2 ^ a : ℝ → ℝ) :=
  not_decreasing climbs zero_lt_one

theorem strictly_decreasing : ¬ Unary.StrictlyDecreasing (fun a => 2 ^ a : ℝ → ℝ) :=
  not_strictlyDecreasing climbs zero_lt_one

theorem periodic : ¬ Unary.Periodic (fun a => 2 ^ a : ℝ → ℝ) :=
  fun ⟨p, n, h⟩ => e.not_periodic ⟨p, n, fun a x => by have := h a; dsimp only at this ⊢; rw [this]⟩

theorem even : ¬ Unary.Even (fun a => 2 ^ a : ℝ → ℝ) := not_even climbs

theorem anti_identity : Unary.AntiIdentity (fun a => 2 ^ a : ℝ → ℝ) := fun a => (above a).ne'

theorem surjective : ¬ Unary.Surjective (fun a => 2 ^ a : ℝ → ℝ) := e.not_surjective

theorem additive : ¬ Unary.Additive (fun a => 2 ^ a : ℝ → ℝ) :=
  fun h => e.not_additive (by rintro a b _ _ rfl rfl; exact h a b)

theorem multiplicative : ¬ Unary.Multiplicative (fun a => 2 ^ a : ℝ → ℝ) :=
  fun h => e.not_multiplicative (by rintro a b _ _ rfl rfl; exact h a b)

theorem subadditive : ¬ Unary.Subadditive (fun a => 2 ^ a : ℝ → ℝ) :=
  fun h => e.not_subadditive (by rintro a b _ _ rfl rfl; exact ⟨_, rfl, h a b⟩)

theorem has_fixed_point : ¬ Unary.HasFixedPoint (fun a => 2 ^ a : ℝ → ℝ) :=
  fun ⟨x, h⟩ => e.antiIdentity x h

theorem odd : ¬ Unary.Odd (fun a => 2 ^ a : ℝ → ℝ) :=
  fun h => e.not_odd (by rintro a _ rfl; exact h a)

theorem convex : Unary.Convex (fun a => 2 ^ a : ℝ → ℝ) := fun a b t ⟨h, g⟩ => by
  simpa using (convexOn_rpow_left two_pos).2 (Set.mem_univ a) (Set.mem_univ b) h (sub_nonneg.mpr g) (by ring)

theorem analytic : Unary.Analytic (fun a => 2 ^ a : ℝ → ℝ) := fun a => by
  have : (fun a => 2 ^ a : ℝ → ℝ) = fun a => Real.exp (Real.log 2 * a) := funext fun a => Real.rpow_def_of_pos two_pos a
  rw [this]; exact (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)).contDiffAt.analyticAt

theorem exponential : Unary.Exponential (fun a => 2 ^ a : ℝ → ℝ) :=
  fun a b => Real.rpow_add two_pos a b

theorem extensive : Unary.Extensive (fun a => 2 ^ a : ℝ → ℝ) :=
  by
  have two (x : ℝ) : x ≤ 2 ^ x := by
    rcases lt_or_ge x 0 with n | p
    · exact n.le.trans (Real.rpow_pos_of_pos two_pos x).le
    · have a : ((⌊x⌋₊ + 1 : ℕ) : ℝ) ≤ 2 ^ ⌊x⌋₊ := by exact_mod_cast Nat.lt_two_pow_self (n := ⌊x⌋₊)
      have b : (2 : ℝ) ^ (⌊x⌋₊ : ℝ) ≤ 2 ^ x := Real.rpow_le_rpow_of_exponent_le one_le_two (Nat.floor_le p)
      rw [Real.rpow_natCast] at b
      have c := Nat.lt_floor_add_one x
      push_cast at a; linarith
  exact two

theorem superadditive : ¬ Unary.Superadditive (fun a => 2 ^ a : ℝ → ℝ) :=
  fun h => by
  have := h 0 0
  norm_num at this

theorem concave : ¬ Unary.Concave (fun a => 2 ^ a : ℝ → ℝ) :=
  fun h => by
  have h := h 0 2 (1 / 2) ⟨by norm_num, by norm_num⟩
  norm_num at h

theorem isometry : ¬ Unary.Isometry (fun a => 2 ^ a : ℝ → ℝ) :=
  Steepness.not_isometry 0 2 (by norm_num [Real.dist_eq])

theorem uniformly_continuous : ¬ Unary.UniformlyContinuous (fun a => 2 ^ a : ℝ → ℝ) :=
  Slopes.exp2

theorem vertically_asymptotic : ¬ Unary.VerticallyAsymptotic (fun a => 2 ^ a : ℝ → ℝ) :=
  FarAway.continuous (Real.continuous_const_rpow (by norm_num))

theorem horizontally_asymptotic : Unary.HorizontallyAsymptotic (fun a => 2 ^ a : ℝ → ℝ) :=
  FarAway.horizontal_left (tendsto_rpow_atBot_of_base_gt_one 2 (by norm_num))

theorem obliquely_asymptotic : ¬ Unary.ObliquelyAsymptotic (fun a => 2 ^ a : ℝ → ℝ) :=
  FarAway.total_o (FarAway.not_oblique_real
    (FarAway.fast_up (fun n => 2 * n) (fun n => 2 ^ (2 * n : ℝ)) FarAway.twice (fun n => rfl) fun n => by exact_mod_cast FarAway.rpow_big (b := 2) le_rfl n)
    (FarAway.slow_down (fun n => -n) (fun n => 2 ^ (-n : ℝ)) (fun n => le_rfl) (fun n => rfl) fun n => by
      rw [abs_neg, Nat.abs_cast, abs_of_pos (by positivity)]
      exact mul_le_of_le_one_right n.cast_nonneg (Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by linarith [n.cast_nonneg (α := ℝ)]))))

end unary.real.exp2
