import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Odbas.Bounds
import Odbas.Domains
import Odbas.FixedPoints
import Odbas.Hyperbolic
import Odbas.RealAsymptotes
import Odbas.RealOrbits
import Odbas.Slopes
import Odbas.Steepness
import Odbas.SumsProducts
import Odbas.Twice

/-! (ℝ, artanh) -/

namespace unary.real.artanh
open Odbas Odbas.Domains Odbas.Climbing Odbas.Hyperbolic

private theorem zero : (fun a b => (-1 < a ∧ a < 1) ∧ Real.artanh a = b : ℝ → ℝ → Prop) 0 0 := ⟨by norm_num, Real.artanh_zero⟩
private theorem reach (x : ℝ) : (fun a b => (-1 < a ∧ a < 1) ∧ Real.artanh a = b : ℝ → ℝ → Prop) (Real.tanh x) x :=
  ⟨tanh_range x, Real.artanh_tanh x⟩
private theorem no : ¬ (-1 < (1 : ℝ) ∧ (1 : ℝ) < 1) := by norm_num
private theorem back {a x : ℝ} (h : (fun a b => (-1 < a ∧ a < 1) ∧ Real.artanh a = b : ℝ → ℝ → Prop) a x) : Real.tanh x = a := by
  rw [← h.2, Real.tanh_artanh h.1]
private theorem injective' : PartialUnary.Injective (fun a b => (-1 < a ∧ a < 1) ∧ Real.artanh a = b : ℝ → ℝ → Prop) :=
  fun _ _ _ h k => (back h).symm.trans (back k)
private theorem climbs {a b x y : ℝ} (h : (fun a b => (-1 < a ∧ a < 1) ∧ Real.artanh a = b : ℝ → ℝ → Prop) a x)
    (k : (fun a b => (-1 < a ∧ a < 1) ∧ Real.artanh a = b : ℝ → ℝ → Prop) b y) (l : a < b) : x < y := by
  rwa [← back h, ← back k, tanh_strictMono.lt_iff_lt] at l
private theorem regular : Regular (fun a : ℝ => -1 < a ∧ a < 1) Real.artanh := ⟨fun _ h => artanh_contDiffAt h⟩

theorem well_defined :
    PartialUnary.WellDefined (fun a b => (-1 < a ∧ a < 1) ∧ Real.artanh a = b : ℝ → ℝ → Prop) :=
  wellDefined

theorem closed :
    ¬ PartialUnary.Closed (fun a b => (-1 < a ∧ a < 1) ∧ Real.artanh a = b : ℝ → ℝ → Prop) :=
  not_closed no

theorem identity :
    ¬ PartialUnary.Identity (fun a b => (-1 < a ∧ a < 1) ∧ Real.artanh a = b : ℝ → ℝ → Prop) :=
  not_identity no

theorem involutive :
    ¬ PartialUnary.Involutive (fun a b => (-1 < a ∧ a < 1) ∧ Real.artanh a = b : ℝ → ℝ → Prop) :=
  not_involutive no

theorem has_fixed_point :
    PartialUnary.HasFixedPoint (fun a b => (-1 < a ∧ a < 1) ∧ Real.artanh a = b : ℝ → ℝ → Prop) :=
  ⟨0, zero⟩

theorem anti_identity :
    ¬ PartialUnary.AntiIdentity (fun a b => (-1 < a ∧ a < 1) ∧ Real.artanh a = b : ℝ → ℝ → Prop) :=
  not_antiIdentity zero

theorem constant :
    ¬ PartialUnary.Constant (fun a b => (-1 < a ∧ a < 1) ∧ Real.artanh a = b : ℝ → ℝ → Prop) :=
  not_constant zero (b := Real.tanh 1) fun h => zero_ne_one (h.2.symm.trans (reach 1).2)

theorem idempotent :
    ¬ PartialUnary.Idempotent (fun a b => (-1 < a ∧ a < 1) ∧ Real.artanh a = b : ℝ → ℝ → Prop) :=
  not_idempotent (reach 1) fun h => no h.1

theorem unipotent :
    ¬ PartialUnary.Unipotent (fun a b => (-1 < a ∧ a < 1) ∧ Real.artanh a = b : ℝ → ℝ → Prop) :=
  not_unipotent zero zero no

theorem potent :
    ¬ PartialUnary.Potent (fun a b => (-1 < a ∧ a < 1) ∧ Real.artanh a = b : ℝ → ℝ → Prop) :=
  not_potent (reach 1) no

theorem injective :
    PartialUnary.Injective (fun a b => (-1 < a ∧ a < 1) ∧ Real.artanh a = b : ℝ → ℝ → Prop) :=
  injective'

theorem surjective :
    PartialUnary.Surjective (fun a b => (-1 < a ∧ a < 1) ∧ Real.artanh a = b : ℝ → ℝ → Prop) :=
  fun x => ⟨_, reach x⟩

theorem increasing :
    PartialUnary.Increasing (fun a b => (-1 < a ∧ a < 1) ∧ Real.artanh a = b : ℝ → ℝ → Prop) :=
  fun a b x y h k l => by
  rwa [← back h, ← back k, tanh_strictMono.le_iff_le] at l

theorem strictly_increasing :
    PartialUnary.StrictlyIncreasing (fun a b => (-1 < a ∧ a < 1) ∧ Real.artanh a = b : ℝ → ℝ → Prop) :=
  fun _ _ _ _ => climbs

theorem decreasing :
    ¬ PartialUnary.Decreasing (fun a b => (-1 < a ∧ a < 1) ∧ Real.artanh a = b : ℝ → ℝ → Prop) :=
  not_decreasing zero (reach 1) tanh_pos.le (by norm_num)

theorem strictly_decreasing :
    ¬ PartialUnary.StrictlyDecreasing (fun a b => (-1 < a ∧ a < 1) ∧ Real.artanh a = b : ℝ → ℝ → Prop) :=
  not_strictlyDecreasing zero (reach 1) tanh_pos (by norm_num)

theorem odd : PartialUnary.Odd (fun a b => (-1 < a ∧ a < 1) ∧ Real.artanh a = b : ℝ → ℝ → Prop) :=
  fun a x h => by
  have := reach (-x); rwa [Real.tanh_neg, back h] at this

theorem even :
    ¬ PartialUnary.Even (fun a b => (-1 < a ∧ a < 1) ∧ Real.artanh a = b : ℝ → ℝ → Prop) :=
  not_even (reach 1) fun h => by
  have := back h; linarith [tanh_pos]

theorem periodic :
    ¬ PartialUnary.Periodic (fun a b => (-1 < a ∧ a < 1) ∧ Real.artanh a = b : ℝ → ℝ → Prop) :=
  not_periodic injective' zero

theorem additive :
    ¬ PartialUnary.Additive (fun a b => (-1 < a ∧ a < 1) ∧ Real.artanh a = b : ℝ → ℝ → Prop) :=
  not_additive (reach 1) (reach 1) fun h => by
  have := back h; rw [one_add_one_eq_two] at this; linarith [tanh_two]

theorem subadditive :
    ¬ PartialUnary.Subadditive (fun a b => (-1 < a ∧ a < 1) ∧ Real.artanh a = b : ℝ → ℝ → Prop) :=
  not_subadditive (reach 1) (reach 1) fun h k => by
  have := tanh_strictMono.monotone k
  rw [Real.tanh_artanh h, one_add_one_eq_two] at this; linarith [tanh_two]

theorem multiplicative :
    ¬ PartialUnary.Multiplicative (fun a b => (-1 < a ∧ a < 1) ∧ Real.artanh a = b : ℝ → ℝ → Prop) :=
  not_multiplicative (reach 1) (reach 1) fun h => by
  have := back h; rw [mul_one] at this; nlinarith [tanh_pos, (tanh_range 1).2]

theorem convex :
    ¬ PartialUnary.Convex (fun a b => (-1 < a ∧ a < 1) ∧ Real.artanh a = b : ℝ → ℝ → Prop) :=
  not_convex zero (reach (-2)) (t := 1 / 2) (by norm_num) fun h k => by
  have := tanh_strictMono.monotone k
  rw [Real.tanh_artanh h, show 1 / 2 * (0 : ℝ) + (1 - 1 / 2) * -2 = -1 by norm_num, Real.tanh_neg, Real.tanh_neg] at this
  linarith [tanh_two]

theorem continuous :
    PartialUnary.Continuous (fun a b => (-1 < a ∧ a < 1) ∧ Real.artanh a = b : ℝ → ℝ → Prop) :=
  regular.continuous

theorem differentiable :
    PartialUnary.Differentiable (fun a b => (-1 < a ∧ a < 1) ∧ Real.artanh a = b : ℝ → ℝ → Prop) :=
  regular.differentiable

theorem continuously_differentiable :
    PartialUnary.ContinuouslyDifferentiable (fun a b => (-1 < a ∧ a < 1) ∧ Real.artanh a = b : ℝ → ℝ → Prop) :=
  regular.continuouslyDifferentiable

theorem smooth :
    PartialUnary.Smooth (fun a b => (-1 < a ∧ a < 1) ∧ Real.artanh a = b : ℝ → ℝ → Prop) :=
  regular.smooth

theorem analytic :
    PartialUnary.Analytic (fun a b => (-1 < a ∧ a < 1) ∧ Real.artanh a = b : ℝ → ℝ → Prop) :=
  regular.analytic

theorem has_unique_fixed_point :
    PartialUnary.HasUniqueFixedPoint (fun a b => (-1 < a ∧ a < 1) ∧ Real.artanh a = b : ℝ → ℝ → Prop) :=
  ⟨0, by simp, fun y ⟨h, e⟩ => FixedPoints.tanh_eq (by conv_lhs => rw [← e, Real.tanh_artanh h])⟩

theorem eventually_periodic :
    PartialUnary.EventuallyPeriodic (fun a b => (-1 < a ∧ a < 1) ∧ Real.artanh a = b : ℝ → ℝ → Prop) :=
  Orbits.artanh_ends

theorem exponential :
    ¬ PartialUnary.Exponential (fun a b => (-1 < a ∧ a < 1) ∧ Real.artanh a = b : ℝ → ℝ → Prop) :=
  SumsProducts.partial_exponential_zero well_defined zero (reach 1) one_ne_zero

theorem logarithmic :
    ¬ PartialUnary.Logarithmic (fun a b => (-1 < a ∧ a < 1) ∧ Real.artanh a = b : ℝ → ℝ → Prop) :=
  SumsProducts.partial_logarithmic (reach 1) (reach 1) fun h => by
    have l := climbs h (reach 1) (by nlinarith [tanh_pos, (tanh_range 1).2]); norm_num at l

theorem extensive :
    ¬ PartialUnary.Extensive (fun a b => (-1 < a ∧ a < 1) ∧ Real.artanh a = b : ℝ → ℝ → Prop) :=
  fun h => by
  have := h (Real.tanh (-1)) (-1) ⟨⟨Real.neg_one_lt_tanh _, Real.tanh_lt_one _⟩, Real.artanh_tanh _⟩
  linarith [Real.neg_one_lt_tanh (-1)]

theorem superadditive :
    ¬ PartialUnary.Superadditive (fun a b => (-1 < a ∧ a < 1) ∧ Real.artanh a = b : ℝ → ℝ → Prop) :=
  fun h => by
  -- 1/2 + 1/2 is too much
  obtain ⟨v, ⟨k, _⟩, _⟩ := h (1 / 2) (1 / 2) _ _ ⟨by norm_num, rfl⟩ ⟨by norm_num, rfl⟩
  norm_num at k

theorem bounded :
    ¬ PartialUnary.Bounded (fun a b => (-1 < a ∧ a < 1) ∧ Real.artanh a = b : ℝ → ℝ → Prop) :=
  Bounds.of_surjective_part surjective

theorem concave :
    ¬ PartialUnary.Concave (fun a b => (-1 < a ∧ a < 1) ∧ Real.artanh a = b : ℝ → ℝ → Prop) :=
  fun h => by
  -- half of tanh(2) is less than tanh(1)
  obtain ⟨v, ⟨⟨k0, k1⟩, k⟩, l⟩ := h 0 (Real.tanh 2) (1 / 2) 0 2 ⟨by norm_num, Real.artanh_zero⟩ ⟨⟨Real.neg_one_lt_tanh _, Real.tanh_lt_one _⟩, Real.artanh_tanh _⟩ ⟨by norm_num, by norm_num⟩
  have l : Real.artanh (Real.tanh 1) ≤ v := by rw [Real.artanh_tanh]; linarith
  rw [← k, Real.artanh_le_artanh_iff ⟨Real.neg_one_lt_tanh _, Real.tanh_lt_one _⟩ ⟨k0, k1⟩] at l
  have c := Real.cosh_pos 1
  have s : 0 < Real.sinh 1 := Real.sinh_pos_iff.mpr one_pos
  have d : Real.tanh 2 = 2 * Real.sinh 1 * Real.cosh 1 / (Real.cosh 1 ^ 2 + Real.sinh 1 ^ 2) := by
    rw [Real.tanh_eq_sinh_div_cosh, show (2 : ℝ) = 2 * 1 by norm_num, Real.sinh_two_mul, Real.cosh_two_mul, mul_one]
  rw [d, Real.tanh_eq_sinh_div_cosh, show 1 / 2 * 0 + (1 - 1 / 2) * (2 * Real.sinh 1 * Real.cosh 1 / (Real.cosh 1 ^ 2 + Real.sinh 1 ^ 2)) =
    Real.sinh 1 * Real.cosh 1 / (Real.cosh 1 ^ 2 + Real.sinh 1 ^ 2) by ring, div_le_div_iff₀ c (by positivity)] at l
  nlinarith [pow_pos s 3]

theorem isometry :
    ¬ PartialUnary.Isometry (fun a b => (-1 < a ∧ a < 1) ∧ Real.artanh a = b : ℝ → ℝ → Prop) :=
  Steepness.not_isometry_part (a := Real.tanh 2) (x := 2) ⟨⟨Real.neg_one_lt_tanh _, Real.tanh_lt_one _⟩, Real.artanh_tanh _⟩ (b := 0) (y := 0) ⟨by norm_num, Real.artanh_zero⟩ (by
    have := abs_lt.mpr ⟨Real.neg_one_lt_tanh 2, Real.tanh_lt_one 2⟩
    rw [Real.dist_eq, Real.dist_eq, sub_zero, sub_zero]; norm_num; intro; linarith)

theorem uniformly_continuous :
    ¬ PartialUnary.UniformlyContinuous (fun a b => (-1 < a ∧ a < 1) ∧ Real.artanh a = b : ℝ → ℝ → Prop) :=
  Slopes.artanh

theorem lipschitz :
    ¬ PartialUnary.Lipschitz (fun a b => (-1 < a ∧ a < 1) ∧ Real.artanh a = b : ℝ → ℝ → Prop) :=
  fun h => uniformly_continuous (Steepness.uniform_part h)

theorem vertically_asymptotic :
    PartialUnary.VerticallyAsymptotic (fun a b => (-1 < a ∧ a < 1) ∧ Real.artanh a = b : ℝ → ℝ → Prop) :=
  FarAway.left_of 1 FarAway.far_top (Filter.mem_of_superset (Ioo_mem_nhdsLT (by norm_num : (-1 : ℝ) < 1)) fun _ h => h) FarAway.artanh_up

theorem horizontally_asymptotic :
    ¬ PartialUnary.HorizontallyAsymptotic (fun a b => (-1 < a ∧ a < 1) ∧ Real.artanh a = b : ℝ → ℝ → Prop) :=
  FarAway.none_h (-1) 1 fun a x e => ⟨e.1.1.le, e.1.2.le⟩

theorem obliquely_asymptotic :
    ¬ PartialUnary.ObliquelyAsymptotic (fun a b => (-1 < a ∧ a < 1) ∧ Real.artanh a = b : ℝ → ℝ → Prop) :=
  FarAway.none_o (-1) 1 fun a x e => ⟨e.1.1.le, e.1.2.le⟩

end unary.real.artanh
