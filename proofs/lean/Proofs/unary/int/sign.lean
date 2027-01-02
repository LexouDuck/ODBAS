import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Topology.Instances.Int
import Mathlib.Topology.Order.Basic
import Odbas
import Odbas.Analysis
import Odbas.FarAway
import Odbas.Jumps
import Odbas.Twice

/-! (ℤ, sgn) -/

namespace unary.int.sign
open Odbas

theorem closed : Odbas.Unary.Closed Int.sign := fun _ => ⟨_, rfl⟩

theorem has_fixed_point : Odbas.Unary.HasFixedPoint Int.sign := ⟨0, rfl⟩

theorem identity : ¬ Odbas.Unary.Identity Int.sign := fun h => absurd (h 2) (by decide)

theorem constant : ¬ Odbas.Unary.Constant Int.sign := fun h => absurd (h 0 1) (by decide)

theorem idempotent : Odbas.Unary.Idempotent Int.sign := fun _ => Int.sign_sign

theorem unipotent : ¬ Odbas.Unary.Unipotent Int.sign := fun h => absurd (h 0 1) (by decide)

theorem well_defined : Odbas.Unary.WellDefined Int.sign := fun _ _ h => by rw [h]

theorem increasing : Odbas.Unary.Increasing Int.sign :=
  fun a b h => by grind [Int.sign_eq_one_iff_pos, Int.sign_eq_neg_one_iff_neg, Int.sign_eq_zero_iff_zero]

theorem decreasing : ¬ Odbas.Unary.Decreasing Int.sign := fun h => absurd (h 0 1) (by decide)

theorem even : ¬ Odbas.Unary.Even Int.sign := fun h => absurd (h 1) (by decide)

theorem odd : Odbas.Unary.Odd Int.sign := fun _ => Int.sign_neg _

theorem additive : ¬ Odbas.Unary.Additive Int.sign := fun h => absurd (h 1 1) (by decide)

theorem multiplicative : Odbas.Unary.Multiplicative Int.sign := fun a b => Int.sign_mul a b

theorem subadditive : ¬ Odbas.Unary.Subadditive Int.sign :=
  fun h => absurd (h 2 (-1)) (by decide)

theorem continuous : Unary.Continuous Int.sign := continuous_of_discreteTopology

theorem has_unique_fixed_point : ¬ Unary.HasUniqueFixedPoint Int.sign :=
  Twice.two 0 1 (by norm_num) (by norm_num) (by norm_num)

theorem exponential : ¬ Unary.Exponential Int.sign :=
  fun h => absurd (h 0 1) (by decide)

theorem bounded : Unary.Bounded Int.sign :=
  ⟨-1, 1, fun a => by rcases Int.lt_trichotomy a 0 with h | h | h <;> simp [h, Int.sign_eq_one_of_pos, Int.sign_eq_neg_one_of_neg]⟩

theorem lipschitz : Unary.Lipschitz Int.sign :=
  Steepness.lipschitz 2 zero_le_two fun a b => by
    rcases eq_or_ne a b with rfl | n
    · simp
    · have l : (1 : ℝ) ≤ dist a b := by
        rw [Int.dist_eq]; exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr n)
      refine le_trans ?_ (mul_le_mul_of_nonneg_left l zero_le_two)
      rw [Int.dist_eq]
      rcases Int.sign_trichotomy a with h | h | h <;> rcases Int.sign_trichotomy b with k | k | k <;> rw [h, k] <;> norm_num

theorem vertically_asymptotic : ¬ Unary.VerticallyAsymptotic Int.sign :=
  FarAway.discrete_total

theorem horizontally_asymptotic : Unary.HorizontallyAsymptotic Int.sign :=
  FarAway.settled 1 (Set.mem_insert _ _) ((Filter.eventually_gt_atTop 0).mono fun a h => Int.sign_eq_one_of_pos h)

theorem obliquely_asymptotic : ¬ Unary.ObliquelyAsymptotic Int.sign :=
  FarAway.total_o <|
  have h a x (e : Int.sign a = x) : ‖(x : ℝ)‖ ≤ 1 := by
    rw [← e]; rcases Int.sign_trichotomy a with h | h | h <;> rw [h] <;> norm_num
  FarAway.not_oblique_int (FarAway.bounded_slant FarAway.int FarAway.int_top 1 h) (FarAway.bounded_slant FarAway.int FarAway.int_bot 1 h)

end unary.int.sign
