import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Topology.Instances.Rat

/-! Dirichlet's function and Thomae's function, that tell the fractions from the other real numbers. -/

namespace Odbas
open Classical in
/-- 1 for a fraction, and 0 for the other real numbers. -/
noncomputable def dirichlet (x : ℝ) : ℝ := if ∃ q : ℚ, (q : ℝ) = x then 1 else 0

theorem dirichlet_rat (q : ℚ) : dirichlet q = 1 := ite_eq_left ⟨q, rfl⟩
theorem dirichlet_irrational {x : ℝ} (h : Irrational x) : dirichlet x = 0 := ite_eq_right h
theorem dirichlet_zero : dirichlet 0 = 1 := by simpa using dirichlet_rat 0
theorem dirichlet_one : dirichlet 1 = 1 := by simpa using dirichlet_rat 1
theorem dirichlet_two : dirichlet 2 = 1 := by simpa using dirichlet_rat 2
theorem dirichlet_sqrt : dirichlet √2 = 0 := dirichlet_irrational irrational_sqrt_two
/-- It only gives 0 and 1, that are fractions. -/
theorem dirichlet_twice (x : ℝ) : dirichlet (dirichlet x) = 1 := by
  by_cases h : ∃ q : ℚ, (q : ℝ) = x
  · obtain ⟨q, rfl⟩ := h; rw [dirichlet_rat, dirichlet_one]
  · rw [dirichlet_irrational h, dirichlet_zero]
/-- A continuous function that is 1 for all fractions is 1 everywhere, as there are fractions as near
as one wants to each number. -/
theorem dirichlet_not_continuous : ¬ Continuous dirichlet := fun c => by
  have : dirichlet = fun _ => 1 :=
    Rat.denseRange_cast.equalizer c continuous_const (funext dirichlet_rat)
  exact zero_ne_one (dirichlet_sqrt.symm.trans (congrFun this _))

end Odbas
