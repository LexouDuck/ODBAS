import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Normed.Field.Lemmas
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Odbas.Analysis
import Odbas.ExactRoots
import Odbas.Exponentials

/-! Powers of 2 and of 10, and their logarithms, for rational and for real numbers. -/

namespace Odbas

/-- As smooth as one wants. -/
def AllSmooth (f : ℚ → ℚ → Prop) : Prop := PartialUnary.Differentiable f ∧
  PartialUnary.ContinuouslyDifferentiable f ∧ PartialUnary.Smooth f ∧ PartialUnary.Analytic f

/-- A function on ℚ whose numbers are all away from each other. There, any function is as smooth as one
wants: near one of these numbers it has the same values as a constant. -/
theorem smooth_of_isolated {f : ℚ → ℚ → Prop} (w : PartialUnary.WellDefined f)
    (h : ∀ a x, f a x → ∃ ε > 0, ∀ c y, f c y → |c - a| < ε → c = a) :
    AllSmooth f := by
  classical
  let g (a : ℚ) : ℚ := if h : ∃ x, f a x then h.choose else 0
  have e : PartialUnary.Extends f g := fun a x k => by
    show (if h : ∃ x, f a x then h.choose else 0) = x
    rw [dite_eq_left ⟨x, k⟩]; exact w _ _ _ _ rfl (⟨x, k⟩ : ∃ x, f a x).choose_spec k
  have near (a : ℚ) (d : a ∈ PartialUnary.domain f) :
      g =ᶠ[nhdsWithin a (PartialUnary.domain f)] fun _ => g a := by
    obtain ⟨x, k⟩ := d
    obtain ⟨ε, p, h⟩ := h a x k
    have p : (0 : ℝ) < ε := by exact_mod_cast p
    filter_upwards [inter_mem_nhdsWithin _ (Metric.ball_mem_nhds a p)] with c ⟨⟨y, l⟩, b⟩
    rw [h c y l (by rw [Metric.mem_ball, Rat.dist_eq] at b; exact_mod_cast b)]
  exact ⟨⟨g, e, fun a d => (differentiableWithinAt_const _).congr_of_eventuallyEq (near a d) rfl⟩,
    ⟨g, e, fun a d => contDiffWithinAt_const.congr_of_eventuallyEq (near a d) rfl⟩,
    ⟨g, e, fun a d => contDiffWithinAt_const.congr_of_eventuallyEq (near a d) rfl⟩,
    ⟨g, e, fun a d => analyticWithinAt_const.congr_of_eventuallyEq (near a d) rfl⟩⟩

namespace Exponential
open PartialUnary

/-- Already for the whole part of x. -/
theorem lt_rpow {b : ℝ} (h : 2 ≤ b) (x : ℝ) : x < b ^ x := by
  rcases le_or_gt x 0 with n | p
  · exact n.trans_lt (Real.rpow_pos_of_pos (by linarith) x)
  · calc x < ⌊x⌋₊ + 1 := Nat.lt_floor_add_one x
      _ ≤ 2 ^ ⌊x⌋₊ := by exact_mod_cast (Nat.lt_two_pow_self (n := ⌊x⌋₊))
      _ ≤ b ^ ⌊x⌋₊ := pow_le_pow_left₀ zero_le_two h _
      _ = b ^ (⌊x⌋₊ : ℝ) := (Real.rpow_natCast b _).symm
      _ ≤ b ^ x := Real.rpow_le_rpow_of_exponent_le (by linarith) (Nat.floor_le p.le)

theorem real {b : ℝ} (h : 2 ≤ b) : Exponential (fun x a : ℝ => b ^ x = a) b where
  two_le := h
  one h k := h.symm.trans k
  climbs := by rintro a c _ _ rfl rfl l; exact Real.rpow_lt_rpow_of_exponent_lt (by linarith) l
  pos := by rintro a _ rfl; exact Real.rpow_pos_of_pos (by linarith) a
  above := by rintro a _ rfl; exact lt_rpow h a
  at_zero := Real.rpow_zero b
  at_one := Real.rpow_one b
  at_two := by rw [Real.rpow_two, sq]
  at_four := by rw [show (4 : ℝ) = (4 : ℕ) by norm_num, Real.rpow_natCast]; ring

theorem logb_iff {b : ℝ} (h : 2 ≤ b) (a x : ℝ) : 0 < a ∧ Real.logb b a = x ↔ b ^ x = a :=
  ⟨fun ⟨p, e⟩ => by rw [← e, Real.rpow_logb] <;> linarith,
  fun e => e ▸ ⟨Real.rpow_pos_of_pos (by linarith) x, Real.logb_rpow (by linarith) (by linarith)⟩⟩
theorem real_log {b : ℝ} (h : 2 ≤ b) : Exponential (fun x a : ℝ => 0 < a ∧ Real.logb b a = x) b := by
  simpa only [logb_iff h] using real h

/-! ### On ℚ, where a power is only defined if it is a fraction -/

variable {b : ℝ} {q : ℚ} (h : 2 ≤ b) (hq : (q : ℝ) = b)
include h hq
theorem rat : Exponential (fun x a : ℚ => b ^ (x : ℝ) = a) q where
  two_le := by exact_mod_cast hq ▸ h
  one k l := by exact_mod_cast k.symm.trans l
  climbs k l m := by exact_mod_cast (real h).climbs k l (by exact_mod_cast m)
  pos k := by exact_mod_cast (real h).pos k
  above k := by exact_mod_cast (real h).above k
  at_zero := by simp
  at_one := by simp [hq]
  at_two := by rw [Rat.cast_ofNat, (real h).at_two, ← hq]; push_cast; ring
  at_four := by rw [Rat.cast_ofNat, (real h).at_four, ← hq]; push_cast; ring

/-- If b^(m/n) is a fraction r, then bᵐ = rⁿ. The prime 2 is there m times on the left, and a multiple of
n times on the right. So m/n is a whole number. -/
theorem whole (two : padicValRat 2 q = 1) {x a : ℚ} (k : b ^ (x : ℝ) = a) : ∃ m : ℤ, x = m := by
  refine ⟨padicValRat 2 a, ?_⟩
  have a0 : a ≠ 0 := fun e => (Real.rpow_pos_of_pos (by linarith : 0 < b) (x : ℝ)).ne' (by rw [k, e, Rat.cast_zero])
  have q0 : q ≠ 0 := fun e => by rw [e] at two; simp at two
  have e : q ^ x.num = a ^ x.den := by
    have : ((q ^ x.num : ℚ) : ℝ) = (a ^ x.den : ℚ) := by
      push_cast
      rw [← k, hq, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith), ← Real.rpow_intCast]
      congr 1; exact_mod_cast (Rat.mul_den_eq_num x).symm
    exact_mod_cast this
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have v := congrArg (padicValRat 2) e
  rw [padicValRat.zpow, padicValRat.pow, two, mul_one] at v
  have d : (x.den : ℚ) ≠ 0 := by exact_mod_cast x.den_ne_zero
  have v : (x.num : ℚ) = x.den * padicValRat 2 a := by exact_mod_cast v
  rw [← mul_left_cancel_iff_of_pos (show (0 : ℚ) < x.den by exact_mod_cast x.den_pos), ← v, mul_comm]
  exact Rat.mul_den_eq_num x

theorem not_half (two : padicValRat 2 q = 1) (a : ℚ) : ¬ b ^ ((1 / 2 : ℚ) : ℝ) = a := fun k => by
  obtain ⟨m, e⟩ := whole h hq two k
  have : (1 : ℚ) = 2 * m := by linarith
  have : (1 : ℤ) = 2 * m := by exact_mod_cast this
  omega

theorem rat_continuous : PartialUnary.Continuous (fun x a : ℚ => b ^ (x : ℝ) = a) :=
  ExactRoots.continuous_of_real (g := fun x => b ^ x) (fun _ _ k => k) fun _ _ _ =>
    Real.continuousAt_const_rpow (by linarith)
theorem rat_log_continuous : PartialUnary.Continuous (fun a x : ℚ => b ^ (x : ℝ) = a) :=
  ExactRoots.continuous_of_real (g := Real.logb b) (fun _ _ k => by rw [← k, Real.logb_rpow] <;> linarith)
    fun _ _ k => Real.continuousAt_logb ((real h).pos k).ne'

/-- The numbers with a power are the whole ones. -/
theorem rat_smooth (two : padicValRat 2 q = 1) : AllSmooth (fun x a : ℚ => b ^ (x : ℝ) = a) :=
  smooth_of_isolated (rat h hq).wellDefined fun a x k =>
  ⟨1, one_pos, fun c y l d => by
    obtain ⟨m, rfl⟩ := whole h hq two k
    obtain ⟨n, rfl⟩ := whole h hq two l
    have : |n - m| < 1 := by exact_mod_cast d
    rw [Int.abs_lt_one_iff, sub_eq_zero] at this; rw [this]⟩
/-- From a power to the next one, it at least doubles. -/
theorem rat_log_smooth (two : padicValRat 2 q = 1) : AllSmooth (fun a x : ℚ => b ^ (x : ℝ) = a) :=
  smooth_of_isolated (Log.wellDefined (L := fun a x : ℚ => b ^ (x : ℝ) = a) (rat h hq)) fun a x k =>
  ⟨a / 2, half_pos ((rat h hq).pos k), fun c y l d => by
    have far {a c x y : ℚ} (k : b ^ (x : ℝ) = a) (l : b ^ (y : ℝ) = c) (m : x < y) : 2 * a ≤ c := by
      obtain ⟨i, rfl⟩ := whole h hq two k
      obtain ⟨j, rfl⟩ := whole h hq two l
      have m : (i : ℝ) + 1 ≤ j := by exact_mod_cast (by exact_mod_cast m : i < j)
      have s : (2 : ℝ) * a ≤ c := by
        rw [← k, ← l]
        calc 2 * b ^ (((i : ℚ)) : ℝ) ≤ b ^ ((i : ℚ) : ℝ) * b := by
              rw [mul_comm]; exact mul_le_mul_of_nonneg_left h (Real.rpow_nonneg (by linarith) _)
          _ = b ^ ((i : ℝ) + 1) := by rw [Real.rpow_add_one (by linarith), Rat.cast_intCast]
          _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by linarith) (by rw [Rat.cast_intCast]; exact m)
      exact_mod_cast s
    have p := (rat h hq).pos k
    rw [abs_lt] at d
    rcases lt_trichotomy x y with m | rfl | m
    · linarith [far k l m]
    · exact_mod_cast l.symm.trans k
    · linarith [far l k m, (rat h hq).pos l]⟩

end Exponential
end Odbas
