import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Rat.Floor
import Mathlib.Topology.Instances.Rat
import Odbas.Analysis

/-! |x|, the sign, and the ways to round a number: what is the same on ℚ and on ℝ. -/

namespace Odbas.Functions
open Unary Filter Topology

section
variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable [TopologicalSpace K] [OrderTopology K]

/-- Just below `a`, `f` is the same as a continuous `g`, but `g(a)` is not `f(a)`. -/
theorem jump_below {f : K → K} (g : K → K) {a b : K} (hb : b < a) (h : ∀ x, b < x → x < a → f x = g x)
    (hg : _root_.Continuous g) (n : g a ≠ f a) : ¬ Unary.Continuous f := fun c => by
  refine n (tendsto_nhds_unique ?_ (c.continuousWithinAt (s := Set.Iio a) (x := a)))
  refine Tendsto.congr' ?_ (hg.continuousWithinAt (s := Set.Iio a) (x := a))
  filter_upwards [Ioo_mem_nhdsLT hb] with x hx
  exact (h x hx.1 hx.2).symm
theorem jump_above {f : K → K} (g : K → K) {a b : K} (hb : a < b) (h : ∀ x, a < x → x < b → f x = g x)
    (hg : _root_.Continuous g) (n : g a ≠ f a) : ¬ Unary.Continuous f := fun c => by
  refine n (tendsto_nhds_unique ?_ (c.continuousWithinAt (s := Set.Ioi a) (x := a)))
  refine Tendsto.congr' ?_ (hg.continuousWithinAt (s := Set.Ioi a) (x := a))
  filter_upwards [Ioo_mem_nhdsGT hb] with x hx
  exact (h x hx.1 hx.2).symm

end

section
variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [FloorRing K]

/-- Removes what is after the decimal point. -/
abbrev trunc (x : K) : K := if 0 ≤ x then (⌊x⌋ : K) else (⌈x⌉ : K)
abbrev sign (x : K) : K := if 0 < x then 1 else if x < 0 then -1 else 0

/-- The nearest integer. Of a number halfway between two, it is the one further from 0. -/
def nearest (x : K) : ℤ := if 0 ≤ x then ⌊x + 1 / 2⌋ else ⌈x - 1 / 2⌉
theorem nearest_nonneg {x : K} (h : 0 ≤ x) : nearest x = ⌊x + 1 / 2⌋ := ite_eq_left h
theorem nearest_neg (x : K) : nearest (-x) = -nearest x := by
  have flip (y : K) : ⌈-y - 1 / 2⌉ = -⌊y + 1 / 2⌋ := by rw [← Int.ceil_neg]; congr 1; ring
  rcases lt_trichotomy x 0 with h | rfl | h
  · rw [nearest_nonneg (by linarith), nearest, ite_eq_right (by linarith)]
    have := flip (-x); rw [neg_neg] at this; rw [this, neg_neg]
  · norm_num [nearest]
  · rw [nearest_nonneg h.le, nearest, ite_eq_right (by linarith), flip]
theorem nearest_cast (n : ℤ) : nearest (n : K) = n := by
  have floor (m : ℤ) : ⌊(m : K) + 1 / 2⌋ = m := by
    rw [Int.floor_eq_iff]; constructor <;> linarith
  rcases le_total 0 (n : K) with h | h
  · rw [nearest_nonneg h, floor]
  · have := nearest_neg (-(n : K)); rw [neg_neg] at this
    rw [this, nearest_nonneg (by linarith), ← Int.cast_neg, floor, neg_neg]
theorem nearest_mono {a b : K} (h : a ≤ b) : nearest a ≤ nearest b := by
  have up {a b : K} (ha : 0 ≤ a) (h : a ≤ b) : nearest a ≤ nearest b := by
    rw [nearest_nonneg ha, nearest_nonneg (ha.trans h)]; exact Int.floor_mono (by linarith)
  have sign {a : K} (ha : 0 ≤ a) : 0 ≤ nearest a := by
    rw [nearest_nonneg ha]; exact Int.floor_nonneg.mpr (by linarith)
  have flip (a : K) : nearest a = -nearest (-a) := by rw [nearest_neg, neg_neg]
  rcases le_total 0 a with ha | ha
  · exact up ha h
  rcases le_total 0 b with hb | hb
  · have := sign (a := -a) (by linarith); have := sign hb; rw [flip a]; linarith
  · rw [flip a, flip b]; exact neg_le_neg (up (by linarith) (by linarith))
theorem nearest_increasing : Increasing (fun x : K => (nearest x : K)) := fun _ _ h =>
  Int.cast_le.mpr (nearest_mono h)
theorem trunc_idempotent : Idempotent (trunc : K → K) := fun a => by
  by_cases h : 0 ≤ a
  · have : (0 : K) ≤ ⌊a⌋ := by exact_mod_cast Int.floor_nonneg.mpr h
    simp [trunc, h, this]
  · simp only [trunc, h, ite_false]
    split_ifs <;> simp
theorem trunc_increasing : Increasing (trunc : K → K) := fun a b h => by
  unfold trunc
  split_ifs with ha hb hb
  · exact_mod_cast Int.floor_mono h
  · exact absurd (ha.trans h) hb
  · have h1 : (⌈a⌉ : K) ≤ 0 := by exact_mod_cast Int.ceil_le.mpr (by push_cast; linarith)
    have h2 : (0 : K) ≤ ⌊b⌋ := by exact_mod_cast Int.floor_nonneg.mpr hb
    exact h1.trans h2
  · exact_mod_cast Int.ceil_mono h
theorem trunc_odd : Unary.Odd (trunc : K → K) := fun a => by
  unfold trunc
  rcases lt_trichotomy a 0 with h | rfl | h
  · rw [ite_eq_left (by linarith), ite_eq_right (by linarith), Int.floor_neg]; push_cast; rfl
  · simp
  · rw [ite_eq_right (by linarith), ite_eq_left h.le, Int.ceil_neg]; push_cast; rfl
omit [FloorRing K]
theorem sign_idempotent : Idempotent (sign : K → K) := fun a => by
  unfold sign; split_ifs <;> simp_all <;> linarith
theorem sign_increasing : Increasing (sign : K → K) := fun a b h => by
  unfold sign; split_ifs <;> first | linarith | (exfalso; linarith)
theorem sign_odd : Unary.Odd (sign : K → K) := fun a => by
  rcases lt_trichotomy a 0 with h | rfl | h
  · simp [sign, h, h.not_gt]
  · simp [sign]
  · simp [sign, h, h.not_gt]
theorem sign_multiplicative : Multiplicative (sign : K → K) := fun a b => by
  rcases lt_trichotomy a 0 with h | rfl | h <;> rcases lt_trichotomy b 0 with g | rfl | g
  · simp [sign, h, g, h.not_gt, g.not_gt, mul_pos_of_neg_of_neg h g]
  · simp [sign]
  · simp [sign, h, g, h.not_gt, g.not_gt, mul_neg_of_neg_of_pos h g, (mul_neg_of_neg_of_pos h g).not_gt]
  · simp [sign]
  · simp [sign]
  · simp [sign]
  · simp [sign, h, g, h.not_gt, g.not_gt, mul_neg_of_pos_of_neg h g, (mul_neg_of_pos_of_neg h g).not_gt]
  · simp [sign]
  · simp [sign, h, g, h.not_gt, g.not_gt, mul_pos h g]
theorem abs_convex : Convex (fun x : K => |x|) := fun a b t ⟨h, g⟩ => by
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg h, abs_of_nonneg (sub_nonneg.mpr g)]
theorem abs_not_periodic : ¬ Unary.Periodic (fun x : K => |x|) := fun ⟨p, n, h⟩ => n <| by
  simpa using h 0

end

/-- The slopes at 0 of |x| are 1 and −1. -/
theorem abs_not_differentiable {K : Type*} [NontriviallyNormedField K] [LinearOrder K]
    [IsStrictOrderedRing K] [OrderTopology K] : ¬ Unary.Differentiable (fun x : K => |x|) := fun h => by
  have d := (h 0).hasDerivAt
  have r := d.tendsto_slope_zero_right
  have l := d.tendsto_slope_zero_left
  have r1 : deriv (fun x : K => |x|) 0 = 1 := tendsto_nhds_unique r <| tendsto_const_nhds.congr' <| by
    filter_upwards [self_mem_nhdsWithin] with x hx
    have hx : 0 < x := hx
    simp [abs_of_pos hx, hx.ne']
  have l1 : deriv (fun x : K => |x|) 0 = -1 := tendsto_nhds_unique l <| tendsto_const_nhds.congr' <| by
    filter_upwards [self_mem_nhdsWithin] with x hx
    have hx : x < 0 := hx
    simp [abs_of_neg hx, hx.ne]
  linarith

/-- On ℂ, the slope has to be the same along all lines through 0. -/
theorem two_slopes {f : ℂ → ℂ} (f0 : f 0 = 0) {s t c d : ℂ} (hs : s ≠ 0) (ht : t ≠ 0)
    (h1 : ∀ r : ℝ, 0 < r → f (r * s) = c * (r * s)) (h2 : ∀ r : ℝ, 0 < r → f (r * t) = d * (r * t))
    (n : c ≠ d) : ¬ Unary.Differentiable f := fun h => by
  have slope {s c : ℂ} (hs : s ≠ 0) (h1 : ∀ r : ℝ, 0 < r → f (r * s) = c * (r * s)) :
      deriv f 0 = c := by
    have line : Tendsto (fun r : ℝ => (r : ℂ) * s) (𝓝[>] 0) (𝓝[≠] 0) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · have : Tendsto (fun r : ℝ => (r : ℂ) * s) (𝓝 0) (𝓝 (((0 : ℝ) : ℂ) * s)) :=
          (Complex.continuous_ofReal.mul continuous_const).tendsto 0
        rw [Complex.ofReal_zero, zero_mul] at this
        exact this.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with r hr
        have hr : 0 < r := hr
        exact mul_ne_zero (Complex.ofReal_ne_zero.mpr hr.ne') hs
    refine tendsto_nhds_unique ((h 0).hasDerivAt.tendsto_slope_zero.comp line) ?_
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r hr
    have hr : 0 < r := hr
    have : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
    simp only [Function.comp, zero_add, f0, sub_zero, smul_eq_mul, h1 r hr]
    field_simp
  exact n ((slope hs h1).symm.trans (slope ht h2))

end Odbas.Functions
