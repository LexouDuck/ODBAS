import Mathlib.Basic.Real.Basic
import Mathlib.Order.Lattice
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Odbas.Absorbing
import Odbas.Averages
import Odbas.BoundedLattices
import Odbas.Distances
import Odbas.GeometricMeans
import Odbas.Implications

/-! The interval [0;1], as probabilities, or as the truth values of fuzzy logic: 0 is false, 1 is true,
and there is everything in between. -/

namespace Odbas.UnitInterval

/-- The numbers from 0 to 1. -/
abbrev I := {x : ℝ // 0 ≤ x ∧ x ≤ 1}

/-! ### The operations -/

/-- 1 − a -/
def not (a : I) : I := ⟨1 - a.1, by linarith [a.2.2], by linarith [a.2.1]⟩
/-- a + b − ab: at least one of two independent events. -/
def probOr (a b : I) : I := ⟨a.1 + b.1 - a.1 * b.1, by
  nlinarith [mul_nonneg a.2.1 (sub_nonneg.mpr b.2.2), b.2.1], by
  nlinarith [mul_nonneg (sub_nonneg.mpr a.2.2) (sub_nonneg.mpr b.2.2)]⟩
/-- a + b − 2ab: exactly one of two independent events. -/
def probXor (a b : I) : I := ⟨a.1 + b.1 - 2 * a.1 * b.1, by
  nlinarith [mul_nonneg a.2.1 (sub_nonneg.mpr b.2.2), mul_nonneg b.2.1 (sub_nonneg.mpr a.2.2)], by
  nlinarith [mul_nonneg a.2.1 b.2.1, mul_nonneg (sub_nonneg.mpr a.2.2) (sub_nonneg.mpr b.2.2)]⟩
/-- a + b − 1, or 0 if that is less. -/
noncomputable def strongAnd (a b : I) : I :=
  ⟨max (a.1 + b.1 - 1) 0, le_max_right _ _, max_le (by linarith [a.2.2, b.2.2]) zero_le_one⟩
/-- a + b, or 1 if that is more. -/
noncomputable def strongOr (a b : I) : I :=
  ⟨min (a.1 + b.1) 1, le_min (add_nonneg a.2.1 b.2.1) zero_le_one, min_le_right _ _⟩
/-- 1 − a + b, or 1 if that is more. -/
noncomputable def lukasiewicz (a b : I) : I :=
  ⟨min (1 - a.1 + b.1) 1, le_min (by linarith [a.2.2, b.2.1]) zero_le_one, min_le_right _ _⟩
/-- 1 when a ≤ b, and otherwise b. -/
noncomputable def godel (a b : I) : I := if a.1 ≤ b.1 then ⟨1, by norm_num⟩ else b
/-- 1 when a ≤ b, and otherwise b / a. -/
noncomputable def goguen (a b : I) : I :=
  if h : a.1 ≤ b.1 then ⟨1, by norm_num⟩ else
    ⟨b.1 / a.1, div_nonneg b.2.1 a.2.1, div_le_one_of_le₀ (not_le.mp h).le a.2.1⟩
/-- (a + b) / 2 -/
noncomputable def mean (a b : I) : I :=
  ⟨(a.1 + b.1) / 2, by linarith [a.2.1, b.2.1], by linarith [a.2.2, b.2.2]⟩
/-- 2ab / (a + b), and 0 for 0 and 0. -/
noncomputable def harmonicMean (a b : I) : I := ⟨2 * a.1 * b.1 / (a.1 + b.1),
  div_nonneg (mul_nonneg (mul_nonneg zero_le_two a.2.1) b.2.1) (add_nonneg a.2.1 b.2.1),
  div_le_one_of_le₀ (by
    have := mul_nonneg a.2.1 (sub_nonneg.mpr b.2.2)
    have := mul_nonneg b.2.1 (sub_nonneg.mpr a.2.2)
    linarith) (add_nonneg a.2.1 b.2.1)⟩
/-- √(ab) -/
noncomputable def geometricMean (a b : I) : I := ⟨√(a.1 * b.1), Real.sqrt_nonneg _,
  Real.sqrt_le_one.mpr (mul_le_one₀ a.2.2 b.2.1 b.2.2)⟩
/-- |a − b| -/
def distance (a b : I) : I :=
  ⟨|a.1 - b.1|, abs_nonneg _, abs_le.mpr ⟨by linarith [a.2.1, b.2.2], by linarith [a.2.2, b.2.1]⟩⟩

/-! ### What they are -/

def zero : I := ⟨0, by norm_num⟩
def one : I := ⟨1, by norm_num⟩
noncomputable def half : I := ⟨1 / 2, by norm_num⟩
theorem ne : zero ≠ one := fun h => zero_ne_one (congrArg Subtype.val h)
theorem ne_half {a : I} (h : a.1 ≠ 1 / 2) : a ≠ half := fun e => h (congrArg Subtype.val e)

theorem not_not (a : I) : not (not a) = a := Subtype.ext (sub_sub_cancel 1 a.1)

theorem probOr_monoid : Absorbing.Monoid probOr zero one where
  associative a b c := Subtype.ext (by simp only [probOr]; ring)
  commutative a b := Subtype.ext (by simp only [probOr]; ring)
  neutral a := ⟨Subtype.ext (by simp only [probOr, zero]; ring),
    Subtype.ext (by simp only [probOr, zero]; ring)⟩
  takes a := Subtype.ext (by simp only [probOr, one]; ring)
theorem probOr_half : probOr half half ≠ half := fun h => by
  have := congrArg Subtype.val h; norm_num [probOr, half] at this
theorem probOr_never (x : I) : probOr (probOr half x) half ≠ half := fun h => by
  have := congrArg Subtype.val h; simp only [probOr, half] at this; linarith [x.2.1]
/-- 1 aside, one can go back. -/
theorem probOr_cancel {a b c : I} (h : a ≠ one) (k : probOr a b = probOr a c) : b = c := by
  have k := congrArg Subtype.val k
  simp only [probOr] at k
  have n : 1 - a.1 ≠ 0 := fun e => h (Subtype.ext (by show a.1 = 1; linarith))
  exact Subtype.ext (mul_left_cancel₀ n (by linear_combination k))

theorem probXor_monoid : Absorbing.Monoid probXor zero half where
  associative a b c := Subtype.ext (by simp only [probXor]; ring)
  commutative a b := Subtype.ext (by simp only [probXor]; ring)
  neutral a := ⟨Subtype.ext (by simp only [probXor, zero]; ring),
    Subtype.ext (by simp only [probXor, zero]; ring)⟩
  takes a := Subtype.ext (by simp only [probXor, half]; ring)
theorem half_ne_zero : half ≠ zero := fun h => by
  have := congrArg Subtype.val h; norm_num [half, zero] at this
theorem probXor_one : probXor one one ≠ one := fun h => by
  have := congrArg Subtype.val h; norm_num [probXor, one] at this
noncomputable def fourth : I := ⟨1 / 4, by norm_num⟩
theorem probXor_never (x : I) : probXor (probXor fourth x) fourth ≠ fourth := fun h => by
  have := congrArg Subtype.val h; simp only [probXor, fourth] at this; linarith [x.2.1, x.2.2]
theorem probXor_cancel {a b c : I} (h : a ≠ half) (k : probXor a b = probXor a c) : b = c := by
  have k := congrArg Subtype.val k
  simp only [probXor] at k
  have n : 1 - 2 * a.1 ≠ 0 := fun e => h (Subtype.ext (by show a.1 = 1 / 2; linarith))
  exact Subtype.ext (mul_left_cancel₀ n (by linear_combination k))

/-- Splits a goal about minima and maxima into one for each case. -/
macro "cases_of_min" : tactic =>
  `(tactic| (simp only [max_def, min_def]; split_ifs <;> linarith))

theorem strongAnd_monoid : Absorbing.Monoid strongAnd one zero where
  associative a b c := Subtype.ext (by
    have := a.2; have := b.2; have := c.2
    simp only [strongAnd]; cases_of_min)
  commutative a b := Subtype.ext (by simp only [strongAnd, add_comm])
  neutral a := by
    have := a.2
    constructor <;> refine Subtype.ext ?_ <;> simp only [strongAnd, one] <;> cases_of_min
  takes a := Subtype.ext (by have := a.2; simp only [strongAnd, zero]; cases_of_min)
theorem strongAnd_half : strongAnd half half ≠ half := fun h => by
  have := congrArg Subtype.val h; norm_num [strongAnd, half] at this
theorem strongAnd_never (x : I) : strongAnd (strongAnd half x) half ≠ half := fun h => by
  have h := congrArg Subtype.val h
  have := x.2
  simp only [strongAnd, half, max_def] at h
  split_ifs at h <;> linarith

theorem strongOr_monoid : Absorbing.Monoid strongOr zero one where
  associative a b c := Subtype.ext (by
    have := a.2; have := b.2; have := c.2
    simp only [strongOr]; cases_of_min)
  commutative a b := Subtype.ext (by simp only [strongOr, add_comm])
  neutral a := by
    have := a.2
    constructor <;> refine Subtype.ext ?_ <;> simp only [strongOr, zero] <;> cases_of_min
  takes a := Subtype.ext (by have := a.2; simp only [strongOr, one]; cases_of_min)
theorem strongOr_half : strongOr half half ≠ half := fun h => by
  have := congrArg Subtype.val h; norm_num [strongOr, half] at this
theorem strongOr_never (x : I) : strongOr (strongOr half x) half ≠ half := fun h => by
  have h := congrArg Subtype.val h
  have := x.2
  simp only [strongOr, half, min_def] at h
  split_ifs at h <;> linarith

theorem min_bounded : Bounded.Bounded (min : I → I → I) one zero :=
  ⟨min_assoc, min_comm, min_self, fun a => ⟨min_eq_left a.2.2, min_eq_right a.2.2⟩,
    fun a => min_eq_left a.2.1⟩
theorem max_bounded : Bounded.Bounded (max : I → I → I) zero one :=
  ⟨max_assoc, max_comm, max_self, fun a => ⟨max_eq_left a.2.1, max_eq_right a.2.1⟩,
    fun a => max_eq_left a.2.2⟩

theorem lukasiewicz_implication : Implications.Implication lukasiewicz one zero where
  self a := Subtype.ext (by simp [lukasiewicz, one])
  from_true a := Subtype.ext (by simp [lukasiewicz, one, a.2.2])
  to_true a := Subtype.ext (by have := a.2; simp only [lukasiewicz, one]; cases_of_min)
  from_false a := Subtype.ext (by have := a.2; simp only [lukasiewicz, one, zero]; cases_of_min)
  two := ne.symm
theorem godel_implication : Implications.Implication godel one zero where
  self a := by simp [godel, one]
  from_true a := by
    by_cases h : (1 : ℝ) ≤ a.1
    · exact Subtype.ext (by simp [godel, one, h, le_antisymm a.2.2 h])
    · simp [godel, one, h]
  to_true a := by simp [godel, one, a.2.2]
  from_false a := by simp [godel, one, zero, a.2.1]
  two := ne.symm
theorem goguen_implication : Implications.Implication goguen one zero where
  self a := by simp [goguen, one]
  from_true a := by
    by_cases h : (1 : ℝ) ≤ a.1
    · exact Subtype.ext (by simp [goguen, one, h, le_antisymm a.2.2 h])
    · simp [goguen, one, h]
  to_true a := by simp [goguen, one, a.2.2]
  from_false a := by simp [goguen, one, zero, a.2.1]
  two := ne.symm
/-- a ⇒ (b ⇒ c) says the same as (a ⇒ b) ⇒ (a ⇒ c). -/
theorem godel_leftAutodistributive : Binary.LeftAutodistributive godel := fun a b c => by
  have := c.2.2
  by_cases h1 : b.1 ≤ c.1 <;> by_cases h2 : a.1 ≤ b.1 <;> by_cases h3 : a.1 ≤ c.1 <;>
    simp [godel, h1, h2, h3, a.2.2] <;> first | (intro h; exfalso; linarith) |
      exact fun h => Subtype.ext (le_antisymm this h)
theorem lukasiewicz_not_leftAutodistributive : ¬ Binary.LeftAutodistributive lukasiewicz := fun h => by
  have := congrArg Subtype.val (h half half zero); norm_num [lukasiewicz, half, zero] at this
theorem goguen_not_leftAutodistributive : ¬ Binary.LeftAutodistributive goguen := fun h => by
  have := congrArg Subtype.val (h half half fourth); norm_num [goguen, half, fourth] at this

theorem mean_mean : Averages.Mean mean Subtype.val zero one := ⟨Subtype.ext, fun _ _ => rfl, ne⟩
theorem harmonicMean_harmonic : Averages.Harmonic harmonicMean Subtype.val zero half one :=
  ⟨Subtype.ext, fun _ _ => rfl, fun a => a.2.1, rfl, rfl, rfl⟩
theorem geometricMean_geometric : GeometricMeans.Geometric geometricMean Subtype.val :=
  ⟨Subtype.ext, fun _ _ => rfl⟩
theorem distance_distance : Distances.Distance distance Subtype.val zero :=
  ⟨Subtype.ext, fun _ _ => rfl, fun a => a.2.1, rfl⟩
theorem half_positive : 0 < half.1 := by norm_num [half]
theorem half_double : one.1 = 2 * half.1 := by norm_num [half, one]

end Odbas.UnitInterval
