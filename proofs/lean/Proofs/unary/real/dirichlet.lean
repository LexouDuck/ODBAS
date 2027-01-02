import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Odbas.Analysis
import Odbas.Dirichlet
import Odbas.RealAsymptotes

/-! (ℝ, 𝟏_ℚ) -/

namespace unary.real.dirichlet
open Odbas

theorem well_defined : Unary.WellDefined Odbas.dirichlet := fun _ _ h => by rw [h]

theorem closed : Unary.Closed Odbas.dirichlet := fun _ => ⟨_, rfl⟩

theorem has_fixed_point : Unary.HasFixedPoint Odbas.dirichlet := ⟨1, dirichlet_one⟩

theorem anti_identity : ¬ Unary.AntiIdentity Odbas.dirichlet := fun h => h 1 dirichlet_one

theorem identity : ¬ Unary.Identity Odbas.dirichlet :=
  fun h => zero_ne_one ((h 0).symm.trans dirichlet_zero)

theorem involutive : ¬ Unary.Involutive Odbas.dirichlet :=
  fun h => zero_ne_one ((h 0).symm.trans (dirichlet_twice 0))

theorem constant : ¬ Unary.Constant Odbas.dirichlet :=
  fun h => zero_ne_one (dirichlet_sqrt.symm.trans ((h _ 0).trans dirichlet_zero))

theorem idempotent : ¬ Unary.Idempotent Odbas.dirichlet :=
  fun h => zero_ne_one (dirichlet_sqrt.symm.trans ((h _).symm.trans (dirichlet_twice _)))

theorem unipotent : Unary.Unipotent Odbas.dirichlet :=
  fun a b => (dirichlet_twice a).trans (dirichlet_twice b).symm

theorem potent : ¬ Unary.Potent Odbas.dirichlet := fun h => by
  -- the values of √2 are 0, 1, 1, 1…
  obtain ⟨n, h⟩ := h √2
  have : Unary.power dirichlet √2 (n + 2) = 1 := dirichlet_twice _
  rw [this, dirichlet_sqrt] at h; exact one_ne_zero h

theorem injective : ¬ Unary.Injective Odbas.dirichlet :=
  fun h => h 0 1 zero_ne_one (dirichlet_zero.trans dirichlet_one.symm)

theorem surjective : ¬ Unary.Surjective Odbas.dirichlet := fun h => by
  obtain ⟨x, h⟩ := h 2
  have := dirichlet_twice x; rw [h] at this
  unfold dirichlet at h; split at h <;> norm_num at h

theorem increasing : ¬ Unary.Increasing Odbas.dirichlet :=
  fun h => by have := h 0 √2 (Real.sqrt_nonneg 2); rw [dirichlet_zero, dirichlet_sqrt] at this; norm_num at this

theorem decreasing : ¬ Unary.Decreasing Odbas.dirichlet := fun h => by
  have := h √2 2 (Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩)
  rw [dirichlet_two, dirichlet_sqrt] at this; norm_num at this

theorem strictly_increasing : ¬ Unary.StrictlyIncreasing Odbas.dirichlet :=
  fun h => by have := h 0 1 one_pos; rw [dirichlet_zero, dirichlet_one] at this; exact this.false

theorem strictly_decreasing : ¬ Unary.StrictlyDecreasing Odbas.dirichlet :=
  fun h => by have := h 0 1 one_pos; rw [dirichlet_zero, dirichlet_one] at this; exact this.false

theorem even : Unary.Even Odbas.dirichlet := fun x => by
  by_cases h : ∃ q : ℚ, (q : ℝ) = x
  · obtain ⟨q, rfl⟩ := h; rw [← Rat.cast_neg, dirichlet_rat, dirichlet_rat]
  · rw [dirichlet_irrational h, dirichlet_irrational (Irrational.neg h)]

theorem odd : ¬ Unary.Odd Odbas.dirichlet :=
  fun h => by have := h 0; rw [neg_zero, dirichlet_zero] at this; norm_num at this

theorem periodic : Unary.Periodic Odbas.dirichlet := ⟨1, one_ne_zero, fun x => by
  by_cases h : ∃ q : ℚ, (q : ℝ) = x
  · obtain ⟨q, rfl⟩ := h; rw [show (q : ℝ) + 1 = (q + 1 : ℚ) by push_cast; rfl, dirichlet_rat, dirichlet_rat]
  · rw [dirichlet_irrational h, dirichlet_irrational (by exact_mod_cast Irrational.add_natCast h 1)]⟩

theorem additive : ¬ Unary.Additive Odbas.dirichlet :=
  fun h => by have := h 0 0; rw [add_zero, dirichlet_zero] at this; norm_num at this

theorem multiplicative : ¬ Unary.Multiplicative Odbas.dirichlet := fun h => by
  have := h √2 √2; rw [Real.mul_self_sqrt zero_le_two, dirichlet_two, dirichlet_sqrt] at this; norm_num at this

theorem subadditive : ¬ Unary.Subadditive Odbas.dirichlet := fun h => by
  have := h √2 (-√2)
  rw [add_neg_cancel, dirichlet_zero, dirichlet_sqrt, dirichlet_irrational irrational_sqrt_two.neg] at this
  norm_num at this

theorem convex : ¬ Unary.Convex Odbas.dirichlet := fun h => by
  -- 0 is between √2 and −√2
  have := h √2 (-√2) (1 / 2) (by norm_num)
  rw [show 1 / 2 * √2 + (1 - 1 / 2) * -√2 = 0 by ring, dirichlet_zero, dirichlet_sqrt,
    dirichlet_irrational irrational_sqrt_two.neg] at this
  norm_num at this

theorem continuous : ¬ Unary.Continuous Odbas.dirichlet := dirichlet_not_continuous

theorem has_unique_fixed_point : Unary.HasUniqueFixedPoint Odbas.dirichlet :=
  ⟨1, dirichlet_one, fun y h => by
    by_cases r : ∃ q : ℚ, (q : ℝ) = y
    · obtain ⟨q, rfl⟩ := r; exact h.symm.trans (dirichlet_rat q)
    · have h : 0 = y := (dirichlet_irrational fun ⟨q, e⟩ => r ⟨q, e⟩).symm.trans h
      exact absurd ⟨0, by rw [Rat.cast_zero, h]⟩ r⟩

theorem exponential : ¬ Unary.Exponential Odbas.dirichlet :=
  fun h => by
    have := h √2 (-√2)
    rw [add_neg_cancel, dirichlet_zero, dirichlet_sqrt, zero_mul] at this; norm_num at this

theorem extensive : ¬ Unary.Extensive Odbas.dirichlet :=
  fun h => by have := h 2; rw [dirichlet_two] at this; norm_num at this

theorem superadditive : ¬ Unary.Superadditive Odbas.dirichlet :=
  fun h => by
  have := h 0 0
  rw [add_zero, dirichlet_zero] at this; norm_num at this

theorem bounded : Unary.Bounded Odbas.dirichlet :=
  ⟨0, 1, fun a => by unfold dirichlet; split_ifs <;> norm_num⟩

theorem vertically_asymptotic : ¬ Unary.VerticallyAsymptotic Odbas.dirichlet :=
  FarAway.bounded 0 1 fun a => by unfold dirichlet; split_ifs <;> simp

theorem horizontally_asymptotic : ¬ Unary.HorizontallyAsymptotic Odbas.dirichlet :=
  FarAway.total_h (FarAway.periodic_real (p := 1) one_pos (fun a x => by simp only [PartialUnary.graph, FarAway.dirichlet_turn])
    (dirichlet_zero)
    (dirichlet_sqrt) (by norm_num))

theorem obliquely_asymptotic : ¬ Unary.ObliquelyAsymptotic Odbas.dirichlet :=
  FarAway.total_o (FarAway.periodic_real_slant (p := 1) one_pos (fun a x => by simp only [PartialUnary.graph, FarAway.dirichlet_turn])
    (dirichlet_zero))

end unary.real.dirichlet
