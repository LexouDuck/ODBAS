import Odbas.ComplexAsymptotes
import Odbas.FarAway
import Odbas.Functions
import Odbas.SumsProducts
import Odbas.Twice

/-! (ℂ, sgn) -/

namespace unary.complex.sign
open Odbas

theorem closed : Odbas.Unary.Closed (fun z : ℂ => z / (‖z‖ : ℂ)) := fun _ => ⟨_, rfl⟩

theorem has_fixed_point : Odbas.Unary.HasFixedPoint (fun z : ℂ => z / (‖z‖ : ℂ)) := ⟨0, by simp⟩

theorem identity : ¬ Odbas.Unary.Identity (fun z : ℂ => z / (‖z‖ : ℂ)) := fun h => by
  have := congrArg Complex.re (h 2); norm_num at this

theorem constant : ¬ Odbas.Unary.Constant (fun z : ℂ => z / (‖z‖ : ℂ)) := fun h => by
  have := congrArg Complex.re (h 0 1); norm_num at this

theorem idempotent : Odbas.Unary.Idempotent (fun z : ℂ => z / (‖z‖ : ℂ)) := fun a => by
  rcases eq_or_ne a 0 with rfl | h
  · simp
  · simp [h]

theorem unipotent : ¬ Odbas.Unary.Unipotent (fun z : ℂ => z / (‖z‖ : ℂ)) := fun h => by
  have := congrArg Complex.re (h 0 1); norm_num at this

theorem well_defined : Odbas.Unary.WellDefined (fun z : ℂ => z / (‖z‖ : ℂ)) :=
  fun _ _ h => by rw [h]

theorem even : ¬ Odbas.Unary.Even (fun z : ℂ => z / (‖z‖ : ℂ)) := fun h => by
  have := congrArg Complex.re (h 1); norm_num at this

theorem odd : Odbas.Unary.Odd (fun z : ℂ => z / (‖z‖ : ℂ)) := fun a => by simp [neg_div]

theorem periodic : ¬ Odbas.Unary.Periodic (fun z : ℂ => z / (‖z‖ : ℂ)) :=
  fun ⟨p, n, h⟩ => n (by simpa using h 0)

theorem additive : ¬ Odbas.Unary.Additive (fun z : ℂ => z / (‖z‖ : ℂ)) := fun h => by
  have := congrArg Complex.re (h 1 1); norm_num at this

theorem multiplicative : Odbas.Unary.Multiplicative (fun z : ℂ => z / (‖z‖ : ℂ)) :=
  fun a b => by simp [mul_div_mul_comm]

theorem continuous : ¬ Odbas.Unary.Continuous (fun z : ℂ => z / (‖z‖ : ℂ)) := fun h => by
  -- it is 1 at every 1/n, but not at 0
  have l : Filter.Tendsto (fun n : ℕ => (1 / ((n : ℂ) + 1))) Filter.atTop (nhds 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have := (h.tendsto 0).comp l
  have one : (fun z : ℂ => z / (‖z‖ : ℂ)) ∘ (fun n : ℕ => (1 / ((n : ℂ) + 1))) = fun _ => 1 := by
    ext n
    have e : ‖(n : ℂ) + 1‖ = n + 1 := by exact_mod_cast Complex.norm_natCast (n + 1)
    have : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast n.succ_ne_zero
    simp [e, this]
  rw [one] at this
  have := tendsto_nhds_unique this tendsto_const_nhds
  simp at this

theorem continuous_except : Unary.Except.Continuous (fun z : ℂ => z / (‖z‖ : ℂ)) 0 := fun a h =>
  continuousAt_id.div (Complex.continuous_ofReal.comp continuous_norm).continuousAt
    (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr h))

theorem has_unique_fixed_point : ¬ Unary.HasUniqueFixedPoint (fun z : ℂ => z / (‖z‖ : ℂ)) :=
  Twice.two 0 1 (by simp) (by simp) (zero_ne_one)

theorem exponential : ¬ Unary.Exponential (fun z : ℂ => z / (‖z‖ : ℂ)) :=
  SumsProducts.not_exponential (by simp) (1) (by simp)

theorem vertically_asymptotic : ¬ Unary.VerticallyAsymptotic (fun z : ℂ => z / (‖z‖ : ℂ)) :=
  FarAway.bounded 0 1 FarAway.sign_range

theorem horizontally_asymptotic : ¬ Unary.HorizontallyAsymptotic (fun z : ℂ => z / (‖z‖ : ℂ)) :=
  FarAway.total_h (FarAway.not_horizontal_complex (FarAway.two_on (u := fun n => n + 1) (v := fun n => -(n + 1)) (x := 1) (y := -1) (by norm_num)
    (FarAway.away fun n => by rw [FarAway.size]; linarith) (FarAway.away fun n => by rw [norm_neg, FarAway.size]; linarith) FarAway.sign_right FarAway.sign_left))

theorem obliquely_asymptotic : ¬ Unary.ObliquelyAsymptotic (fun z : ℂ => z / (‖z‖ : ℂ)) :=
  FarAway.total_o (FarAway.not_oblique_complex (FarAway.bounded_slant FarAway.self FarAway.complex_far 1 fun a x e => by
    rw [← (show a / (‖a‖ : ℂ) = x from e), ← dist_zero_right]; exact FarAway.sign_range a))

end unary.complex.sign
