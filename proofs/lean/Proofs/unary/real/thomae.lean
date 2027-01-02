import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Odbas.Analysis
import Odbas.Orbits
import Odbas.RealAsymptotes
import Odbas.Thomae
import Odbas.Twice

/-! (ℝ, T) -/

namespace unary.real.thomae
open Odbas Odbas.Thomae

theorem well_defined : Unary.WellDefined Odbas.thomae := fun _ _ h => by rw [h]

theorem closed : Unary.Closed Odbas.thomae := fun _ => ⟨_, rfl⟩

theorem has_fixed_point : Unary.HasFixedPoint Odbas.thomae := ⟨1, one⟩

theorem anti_identity : ¬ Unary.AntiIdentity Odbas.thomae := fun h => h 1 one

theorem identity : ¬ Unary.Identity Odbas.thomae := fun h => zero_ne_one ((h 0).symm.trans zero)

theorem involutive : ¬ Unary.Involutive Odbas.thomae :=
  fun h => by have := h 0; rw [zero, one] at this; exact one_ne_zero this

theorem constant : ¬ Unary.Constant Odbas.thomae :=
  fun h => zero_ne_one (sqrt.symm.trans ((h _ 0).trans zero))

theorem idempotent : ¬ Unary.Idempotent Odbas.thomae :=
  fun h => by have := h √2; rw [sqrt, zero] at this; exact one_ne_zero this

theorem unipotent : ¬ Unary.Unipotent Odbas.thomae :=
  fun h => by have := h 0 (1 / 2); rw [zero, one, half, half] at this; norm_num at this

theorem potent : ¬ Unary.Potent Odbas.thomae := fun h => by
  -- the values of √2 are 0, 1, 1, 1…
  have : ∀ n, Unary.power thomae √2 (n + 2) = 1 := fun n => by
    induction n with
    | zero => show thomae (thomae √2) = 1; rw [sqrt, zero]
    | succ n ih => exact (congrArg thomae ih).trans one
  obtain ⟨n, h⟩ := h √2
  rw [this, sqrt] at h; exact one_ne_zero h

theorem injective : ¬ Unary.Injective Odbas.thomae :=
  fun h => h 0 1 zero_ne_one (zero.trans one.symm)

theorem surjective : ¬ Unary.Surjective Odbas.thomae := fun h => by
  -- nothing gives 2
  obtain ⟨x, h⟩ := h 2
  by_cases r : ∃ q : ℚ, (q : ℝ) = x
  · obtain ⟨q, rfl⟩ := r
    rw [rat] at h
    have : (1 : ℝ) / q.den ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast q.den_pos) (by positivity)
    linarith
  · rw [irrational r] at h; norm_num at h

theorem increasing : ¬ Unary.Increasing Odbas.thomae :=
  fun h => by have := h 0 (1 / 2) (by norm_num); rw [zero, half] at this; norm_num at this

theorem decreasing : ¬ Unary.Decreasing Odbas.thomae :=
  fun h => by have := h (1 / 2) 1 (by norm_num); rw [one, half] at this; norm_num at this

theorem strictly_increasing : ¬ Unary.StrictlyIncreasing Odbas.thomae :=
  fun h => by have := h 0 1 one_pos; rw [zero, one] at this; exact this.false

theorem strictly_decreasing : ¬ Unary.StrictlyDecreasing Odbas.thomae :=
  fun h => by have := h 0 1 one_pos; rw [zero, one] at this; exact this.false

theorem even : Unary.Even Odbas.thomae := neg

theorem odd : ¬ Unary.Odd Odbas.thomae :=
  fun h => by have := h 0; rw [neg_zero, zero] at this; norm_num at this

theorem periodic : Unary.Periodic Odbas.thomae := ⟨1, one_ne_zero, turn⟩

theorem additive : ¬ Unary.Additive Odbas.thomae :=
  fun h => by have := h 0 0; rw [add_zero, zero] at this; norm_num at this

theorem multiplicative : ¬ Unary.Multiplicative Odbas.thomae := fun h => by
  have := h (1 / 2) (2 : ℤ)
  rw [show (1 / 2 : ℝ) * (2 : ℤ) = 1 by norm_num, one, half, whole] at this; norm_num at this

theorem subadditive : ¬ Unary.Subadditive Odbas.thomae := fun h => by
  have := h √2 (-√2); rw [add_neg_cancel, zero, sqrt, neg_sqrt] at this; norm_num at this

theorem convex : ¬ Unary.Convex Odbas.thomae := fun h => by
  -- 0 is between √2 and −√2
  have := h √2 (-√2) (1 / 2) (by norm_num)
  rw [show 1 / 2 * √2 + (1 - 1 / 2) * -√2 = 0 by ring, zero, sqrt, neg_sqrt] at this
  norm_num at this

theorem continuous : ¬ Unary.Continuous Odbas.thomae := not_continuous

theorem has_unique_fixed_point : ¬ Unary.HasUniqueFixedPoint Odbas.thomae :=
  Twice.two 1 (1 / 2) (one) (half) (by norm_num)

theorem eventually_periodic : Unary.EventuallyPeriodic Odbas.thomae :=
  fun x => by
    -- 1/q stays as it is, and the irrational numbers go to 0, and then to 1
    by_cases h : ∃ q : ℚ, (q : ℝ) = x
    · obtain ⟨q, rfl⟩ := h
      refine ⟨1, 0, ?_⟩
      show thomae (thomae q) = thomae q
      have e : (1 : ℝ) / q.den = ((1 / (q.den : ℚ) : ℚ) : ℝ) := by push_cast; rfl
      rw [rat, e, rat]
      have : (1 / (q.den : ℚ)).den = q.den := by rw [one_div]; exact Rat.inv_natCast_den_of_pos q.pos
      rw [this]; push_cast; rfl
    · refine ⟨2, 0, ?_⟩
      show thomae (thomae (thomae x)) = thomae (thomae x)
      rw [irrational fun ⟨q, e⟩ => h ⟨q, e⟩, zero, one]

theorem exponential : ¬ Unary.Exponential Odbas.thomae :=
  fun h => by have := h (1 / 2) (1 / 2); rw [add_halves, one, half] at this; norm_num at this

theorem extensive : ¬ Unary.Extensive Odbas.thomae :=
  fun h => by have := h 2; rw [show (2 : ℝ) = ((2 : ℤ) : ℝ) by norm_num, Thomae.whole] at this; norm_num at this

theorem superadditive : ¬ Unary.Superadditive Odbas.thomae :=
  fun h => by
  have := h 0 0
  rw [add_zero, Thomae.zero] at this; norm_num at this

theorem bounded : Unary.Bounded Odbas.thomae :=
  ⟨0, 1, fun a => by
  by_cases h : Irrational a
  · rw [Thomae.irrational h]; norm_num
  · obtain ⟨q, rfl⟩ := not_not.mp h
    rw [Thomae.rat]
    have : (1 : ℝ) ≤ q.den := by exact_mod_cast q.den_pos
    exact ⟨by positivity, by rw [div_le_one (by linarith)]; exact this⟩⟩

theorem vertically_asymptotic : ¬ Unary.VerticallyAsymptotic Odbas.thomae :=
  FarAway.bounded 0 1 FarAway.thomae_range

theorem horizontally_asymptotic : ¬ Unary.HorizontallyAsymptotic Odbas.thomae :=
  FarAway.total_h (FarAway.periodic_real (p := 1) one_pos (fun a x => by simp only [PartialUnary.graph, Thomae.turn])
    (Thomae.zero)
    (Thomae.sqrt) (by norm_num))

theorem obliquely_asymptotic : ¬ Unary.ObliquelyAsymptotic Odbas.thomae :=
  FarAway.total_o (FarAway.periodic_real_slant (p := 1) one_pos (fun a x => by simp only [PartialUnary.graph, Thomae.turn])
    (Thomae.zero))

end unary.real.thomae
