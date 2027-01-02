import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Odbas.ComplexAsymptotes
import Odbas.ComplexSlopes
import Odbas.FarAway
import Odbas.Functions

/-! (ℂ, im) -/

namespace unary.complex.im
open Odbas

theorem closed : Odbas.Unary.Closed (fun z : ℂ => (z.im : ℂ)) := fun _ => ⟨_, rfl⟩

theorem has_fixed_point : Odbas.Unary.HasFixedPoint (fun z : ℂ => (z.im : ℂ)) := ⟨0, by simp⟩

theorem identity : ¬ Odbas.Unary.Identity (fun z : ℂ => (z.im : ℂ)) := fun h => by
  have := congrArg Complex.re (h 1); norm_num at this

theorem constant : ¬ Odbas.Unary.Constant (fun z : ℂ => (z.im : ℂ)) := fun h => by
  have := congrArg Complex.re (h 0 Complex.I); norm_num at this

theorem idempotent : ¬ Odbas.Unary.Idempotent (fun z : ℂ => (z.im : ℂ)) := fun h => by
  have := congrArg Complex.re (h Complex.I); norm_num at this

theorem unipotent : Odbas.Unary.Unipotent (fun z : ℂ => (z.im : ℂ)) := fun a b => by simp

theorem potent : ¬ Odbas.Unary.Potent (fun z : ℂ => (z.im : ℂ)) := fun h => by
  -- i gives 1, which gives 0 from then on
  have zero : ∀ n, Unary.power (fun z : ℂ => (z.im : ℂ)) Complex.I (n + 2) = 0 := fun n => by
    simp [Unary.power]
  obtain ⟨n, hn⟩ := h Complex.I
  rw [zero] at hn; simp at hn

theorem well_defined : Odbas.Unary.WellDefined (fun z : ℂ => (z.im : ℂ)) :=
  fun _ _ h => by rw [h]

theorem injective : ¬ Odbas.Unary.Injective (fun z : ℂ => (z.im : ℂ)) :=
  fun h => h 0 1 (by norm_num) (by simp)

theorem surjective : ¬ Odbas.Unary.Surjective (fun z : ℂ => (z.im : ℂ)) := fun h => by
  obtain ⟨x, hx⟩ := h Complex.I
  have := congrArg Complex.im hx; norm_num at this

theorem even : ¬ Odbas.Unary.Even (fun z : ℂ => (z.im : ℂ)) := fun h => by
  have := congrArg Complex.re (h Complex.I); norm_num at this

theorem periodic : Odbas.Unary.Periodic (fun z : ℂ => (z.im : ℂ)) :=
  ⟨1, one_ne_zero, fun a => by simp⟩

theorem additive : Odbas.Unary.Additive (fun z : ℂ => (z.im : ℂ)) := fun a b => by simp

theorem multiplicative : ¬ Odbas.Unary.Multiplicative (fun z : ℂ => (z.im : ℂ)) := fun h => by
  have := congrArg Complex.re (h 1 Complex.I); norm_num at this

theorem continuous : Odbas.Unary.Continuous (fun z : ℂ => (z.im : ℂ)) :=
  Complex.continuous_ofReal.comp Complex.continuous_im

theorem differentiable : ¬ Odbas.Unary.Differentiable (fun z : ℂ => (z.im : ℂ)) :=
  Odbas.Functions.two_slopes (by simp) one_ne_zero Complex.I_ne_zero
    (c := 0) (d := -Complex.I) (fun r _ => by simp)
    (fun r _ => by simp; linear_combination (r : ℂ) * Complex.I_mul_I) (by simp)

theorem has_unique_fixed_point : Unary.HasUniqueFixedPoint (fun z : ℂ => (z.im : ℂ)) :=
  ⟨0, by simp, fun z h => by
    have h : (z.im : ℂ) = z := h
    have i : z.im = 0 := by have := congrArg Complex.im h; simpa using this.symm
    rw [← h, i, Complex.ofReal_zero]⟩

theorem lipschitz : Unary.Lipschitz (fun z : ℂ => (z.im : ℂ)) :=
  ComplexSlopes.im

theorem vertically_asymptotic : ¬ Unary.VerticallyAsymptotic (fun z : ℂ => (z.im : ℂ)) :=
  FarAway.continuous (Complex.continuous_ofReal.comp Complex.continuous_im)

theorem horizontally_asymptotic : ¬ Unary.HorizontallyAsymptotic (fun z : ℂ => (z.im : ℂ)) :=
  FarAway.total_h (FarAway.not_horizontal_complex (FarAway.flees_on FarAway.self (fun n => n * Complex.I) (fun n => n) (FarAway.away fun n => by simp) (fun n => by simp [PartialUnary.graph]) fun n => by simp))

theorem obliquely_asymptotic : ¬ Unary.ObliquelyAsymptotic (fun z : ℂ => (z.im : ℂ)) :=
  FarAway.total_o (FarAway.not_oblique_complex (FarAway.slopes_on FarAway.self FarAway.complex_far 0 (-Complex.I) (by simp) 0 (fun n => n) (fun n => 0) (fun n => n * Complex.I) (fun n => n)
    (FarAway.away fun n => by simp) (FarAway.away fun n => by simp) (fun n => by simp [PartialUnary.graph]) (fun n => by simp [PartialUnary.graph])
    (fun n => by simp) fun n => by simp; linear_combination (n : ℂ) * Complex.I_mul_I))

end unary.complex.im
