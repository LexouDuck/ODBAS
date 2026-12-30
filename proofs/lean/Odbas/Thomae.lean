import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Topology.Instances.Irrational

/-! Thomae's function, whose values say how simple a fraction is. -/

namespace Odbas
open Classical in
/-- 1/q for a fraction p/q that cannot be simplified, and 0 for the other real numbers. -/
noncomputable def thomae (x : ℝ) : ℝ := if h : ∃ q : ℚ, (q : ℝ) = x then 1 / h.choose.den else 0

namespace Thomae
theorem rat (q : ℚ) : thomae q = 1 / q.den := by
  have h : ∃ r : ℚ, (r : ℝ) = q := ⟨q, rfl⟩
  have e : h.choose = q := by exact_mod_cast h.choose_spec
  unfold thomae; rw [dite_eq_left h, e]
theorem irrational {x : ℝ} (h : Irrational x) : thomae x = 0 := dite_eq_right h
theorem whole (n : ℤ) : thomae n = 1 := by simpa using rat n
theorem zero : thomae 0 = 1 := by simpa using whole 0
theorem one : thomae 1 = 1 := by simpa using whole 1
theorem half : thomae (1 / 2) = 1 / 2 := by
  have := rat (1 / 2)
  have d : (1 / 2 : ℚ).den = 2 := by rw [one_div, Rat.inv_ofNat_den]
  rw [d] at this; push_cast at this; exact this
theorem sqrt : thomae √2 = 0 := irrational irrational_sqrt_two
theorem neg_sqrt : thomae (-√2) = 0 := irrational irrational_sqrt_two.neg
theorem neg (x : ℝ) : thomae (-x) = thomae x := by
  by_cases h : ∃ q : ℚ, (q : ℝ) = x
  · obtain ⟨q, rfl⟩ := h; rw [← Rat.cast_neg, rat, rat, Rat.neg_den]
  · rw [irrational h, irrational (Irrational.neg h)]
theorem turn (x : ℝ) : thomae (x + 1) = thomae x := by
  by_cases h : ∃ q : ℚ, (q : ℝ) = x
  · obtain ⟨q, rfl⟩ := h
    rw [show (q : ℝ) + 1 = (q + (1 : ℤ) : ℚ) by push_cast; rfl, rat, rat, Rat.add_intCast_den]
  · rw [irrational h, irrational (by exact_mod_cast Irrational.add_natCast h 1)]
/-- A continuous function that is 0 for all the numbers that are not fractions is 0 everywhere, as
there are such numbers as near as one wants to each number. -/
theorem not_continuous : ¬ Continuous thomae := fun c => by
  have : thomae = fun _ => 0 := Continuous.ext_on dense_irrational c continuous_const fun _ => irrational
  exact one_ne_zero (zero.symm.trans (congrFun this _))
end Thomae
end Odbas
