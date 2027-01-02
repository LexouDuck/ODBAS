import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Odbas.ComplexAsymptotes
import Odbas.ComplexSlopes
import Odbas.FarAway
import Odbas.Functions
import Odbas.Twice

/-! (ℂ, re) -/

namespace unary.complex.re
open Odbas

theorem closed : Odbas.Unary.Closed (fun z : ℂ => (z.re : ℂ)) := fun _ => ⟨_, rfl⟩

theorem has_fixed_point : Odbas.Unary.HasFixedPoint (fun z : ℂ => (z.re : ℂ)) := ⟨0, by simp⟩

theorem identity : ¬ Odbas.Unary.Identity (fun z : ℂ => (z.re : ℂ)) := fun h => by
  have := congrArg Complex.im (h Complex.I); norm_num at this

theorem constant : ¬ Odbas.Unary.Constant (fun z : ℂ => (z.re : ℂ)) := fun h => by
  have := congrArg Complex.re (h 0 1); norm_num at this

theorem idempotent : Odbas.Unary.Idempotent (fun z : ℂ => (z.re : ℂ)) := fun a => by simp

theorem unipotent : ¬ Odbas.Unary.Unipotent (fun z : ℂ => (z.re : ℂ)) := fun h => by
  have := congrArg Complex.re (h 0 1); norm_num at this

theorem well_defined : Odbas.Unary.WellDefined (fun z : ℂ => (z.re : ℂ)) :=
  fun _ _ h => by rw [h]

theorem even : ¬ Odbas.Unary.Even (fun z : ℂ => (z.re : ℂ)) := fun h => by
  have := congrArg Complex.re (h 1); norm_num at this

theorem periodic : Odbas.Unary.Periodic (fun z : ℂ => (z.re : ℂ)) :=
  ⟨Complex.I, Complex.I_ne_zero, fun a => by simp⟩

theorem additive : Odbas.Unary.Additive (fun z : ℂ => (z.re : ℂ)) := fun a b => by simp

theorem multiplicative : ¬ Odbas.Unary.Multiplicative (fun z : ℂ => (z.re : ℂ)) := fun h => by
  have := congrArg Complex.re (h Complex.I Complex.I); norm_num at this

theorem continuous : Odbas.Unary.Continuous (fun z : ℂ => (z.re : ℂ)) :=
  Complex.continuous_ofReal.comp Complex.continuous_re

theorem differentiable : ¬ Odbas.Unary.Differentiable (fun z : ℂ => (z.re : ℂ)) :=
  Odbas.Functions.two_slopes (by simp) one_ne_zero Complex.I_ne_zero
    (c := 1) (d := 0) (fun r _ => by simp) (fun r _ => by simp) (by norm_num)

theorem has_unique_fixed_point : ¬ Unary.HasUniqueFixedPoint (fun z : ℂ => (z.re : ℂ)) :=
  Twice.two 0 1 (by simp) (by simp) (zero_ne_one)

theorem lipschitz : Unary.Lipschitz (fun z : ℂ => (z.re : ℂ)) :=
  ComplexSlopes.re

theorem vertically_asymptotic : ¬ Unary.VerticallyAsymptotic (fun z : ℂ => (z.re : ℂ)) :=
  FarAway.continuous (Complex.continuous_ofReal.comp Complex.continuous_re)

theorem horizontally_asymptotic : ¬ Unary.HorizontallyAsymptotic (fun z : ℂ => (z.re : ℂ)) :=
  FarAway.total_h (FarAway.not_horizontal_complex (FarAway.flees_on FarAway.self (fun n => n) (fun n => n) (FarAway.away fun n => (Complex.norm_natCast n).ge) (fun n => by simp [PartialUnary.graph]) fun n => by simp))

theorem obliquely_asymptotic : ¬ Unary.ObliquelyAsymptotic (fun z : ℂ => (z.re : ℂ)) :=
  FarAway.total_o (FarAway.not_oblique_complex (FarAway.slopes_on FarAway.self FarAway.complex_far 1 0 (by norm_num) 0 (fun n => n) (fun n => n) (fun n => n * Complex.I) (fun n => 0)
    (FarAway.away fun n => by simp) (FarAway.away fun n => by simp) (fun n => by simp [PartialUnary.graph]) (fun n => by simp [PartialUnary.graph])
    (fun n => by simp) fun n => by simp))

end unary.complex.re
