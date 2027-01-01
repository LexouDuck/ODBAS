import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Odbas.NearMisses
import Odbas.PartialOption

/-! How speeds add up in the theory of relativity, when 1 is the speed of light:
(a + b) / (1 + ab). It is only undefined for 1 and −1. -/

namespace Odbas.Speeds
open Partial

abbrev I := {x : ℝ // -1 ≤ x ∧ x ≤ 1}
/-- `(a + b) / (1 + ab)` is defined, and is `c`. -/
abbrev add (a b c : I) : Prop := 1 + a.1 * b.1 ≠ 0 ∧ (a.1 + b.1) / (1 + a.1 * b.1) = c.1

theorem positive {a b : ℝ} (ha : -1 ≤ a ∧ a ≤ 1) (hb : -1 ≤ b ∧ b ≤ 1) (h : 1 + a * b ≠ 0) :
    0 < 1 + a * b := by
  refine lt_of_le_of_ne ?_ h.symm
  nlinarith [mul_nonneg (by linarith : 0 ≤ 1 - a) (by linarith : 0 ≤ 1 + b),
    mul_nonneg (by linarith : 0 ≤ 1 + a) (by linarith : 0 ≤ 1 - b)]
/-- It never goes beyond the speed of light. -/
theorem inside {a b : ℝ} (ha : -1 ≤ a ∧ a ≤ 1) (hb : -1 ≤ b ∧ b ≤ 1) (h : 1 + a * b ≠ 0) :
    -1 ≤ (a + b) / (1 + a * b) ∧ (a + b) / (1 + a * b) ≤ 1 := by
  have p := positive ha hb h
  constructor
  · rw [le_div_iff₀ p]; nlinarith [mul_nonneg (by linarith : 0 ≤ 1 + a) (by linarith : 0 ≤ 1 + b)]
  · rw [div_le_iff₀ p]; nlinarith [mul_nonneg (by linarith : 0 ≤ 1 - a) (by linarith : 0 ≤ 1 - b)]

open Classical in
/-- The same, as a function that may have no result. -/
noncomputable def sum (a b : I) : Option I :=
  if h : 1 + a.1 * b.1 ≠ 0 then some ⟨_, inside a.2 b.2 h⟩ else none
theorem results_sum : results sum = add := by
  funext a b c
  by_cases h : 1 + a.1 * b.1 ≠ 0
  · simp [results, sum, add, h, Subtype.ext_iff]
  · simp [results, sum, add, h]

theorem commutative : Commutative add := fun a b v => by rw [add, add, add_comm b.1, mul_comm b.1]
theorem wellDefined : WellDefined add := by
  rintro a b c d x y rfl rfl ⟨_, k⟩ ⟨_, l⟩; exact Subtype.ext (k.symm.trans l)

/-- If a + b and b + c have no result, or one that c or a cannot be added to, then
1 + ab + bc + ca is 0, and the other way round. -/
theorem half {a b c v : I} (h : ∃ x, add a b x ∧ add x c v) : ∃ x, add b c x ∧ add a x v := by
  obtain ⟨x, ⟨p, hx⟩, q, hv⟩ := h
  rw [← hx] at q hv
  have p' := positive a.2 b.2 p
  have q' := positive (inside a.2 b.2 p) c.2 q
  have s : 0 < 1 + a.1 * b.1 + (a.1 + b.1) * c.1 := by
    have := mul_pos p' q'
    rwa [mul_add, mul_one, ← mul_assoc, mul_div_cancel₀ _ p] at this
  have r : 1 + b.1 * c.1 ≠ 0 := fun r => by
    -- then b and c are 1 and −1, and a does not matter
    have hb := b.2
    have hc := c.2
    have t : (b.1 + c.1) ^ 2 = 0 := by
      have : b.1 ^ 2 ≤ 1 := by nlinarith
      have : c.1 ^ 2 ≤ 1 := by nlinarith
      nlinarith [sq_nonneg (b.1 + c.1)]
    have t := pow_eq_zero_iff (two_ne_zero) |>.mp t
    have : 1 + a.1 * b.1 + (a.1 + b.1) * c.1 = 0 := by linear_combination r + a.1 * t
    linarith
  have r' := positive b.2 c.2 r
  have u : 1 + a.1 * ((b.1 + c.1) / (1 + b.1 * c.1)) ≠ 0 := by
    have : 1 + a.1 * ((b.1 + c.1) / (1 + b.1 * c.1)) =
        (1 + a.1 * b.1 + (a.1 + b.1) * c.1) / (1 + b.1 * c.1) := by field_simp; ring
    rw [this]; positivity
  refine ⟨⟨_, inside b.2 c.2 r⟩, ⟨r, rfl⟩, u, ?_⟩
  rw [← hv, div_eq_div_iff u q]; field_simp; ring
theorem associative : Associative add := fun a b c v => ⟨half, fun ⟨x, h, k⟩ => by
  obtain ⟨y, h, k⟩ := half (a := c) (b := b) (c := a)
    ⟨x, (commutative _ _ _).mp h, (commutative _ _ _).mp k⟩
  exact ⟨y, (commutative _ _ _).mp h, (commutative _ _ _).mp k⟩⟩

private theorem A : Associative (results sum) := results_sum ▸ associative
private theorem C : Commutative (results sum) := results_sum ▸ commutative
theorem flexible : Flexible add := results_sum ▸ flexible_of A
theorem leftAlternative : LeftAlternative add := results_sum ▸ leftAlternative_of A
theorem rightAlternative : RightAlternative add := results_sum ▸ rightAlternative_of A
theorem moufang : Moufang add := results_sum ▸ moufang_of A
theorem jordanIdentity : JordanIdentity add := results_sum ▸ jordanIdentity_of A
theorem powerAssociative : PowerAssociative add := results_sum ▸ powerAssociative_of A
theorem medial : Medial add := results_sum ▸ medial_of A C
theorem leftSemimedial : LeftSemimedial add := results_sum ▸ leftSemimedial_of A C
theorem rightSemimedial : RightSemimedial add := results_sum ▸ rightSemimedial_of A C

def zero : I := ⟨0, by norm_num⟩
def one : I := ⟨1, by norm_num⟩
def minus : I := ⟨-1, by norm_num⟩
noncomputable def slow : I := ⟨1 / 2, by norm_num⟩
theorem ne : one ≠ zero := fun h => one_ne_zero (congrArg Subtype.val h)
theorem slow_ne : slow ≠ zero := fun h => by have := congrArg Subtype.val h; norm_num [slow, zero] at this

theorem neutral : Neutral add zero := fun a => by simp [add, zero]
theorem only {e : I} (h : Neutral add e) : e = zero :=
  wellDefined _ _ _ _ _ _ rfl rfl (neutral e).2 (h zero).1
theorem unital : Unital add := ⟨zero, neutral, fun _ => only⟩
theorem leftUnital : LeftUnital add := ⟨zero, fun a => (neutral a).2, fun e h =>
  wellDefined _ _ _ _ _ _ rfl rfl (neutral e).1 (h zero)⟩
theorem rightUnital : RightUnital add := ⟨zero, fun a => (neutral a).1, fun e h =>
  wellDefined _ _ _ _ _ _ rfl rfl (neutral e).2 (h zero)⟩
/-- Nothing can be added to the speed of light. -/
theorem light {a v : I} (h : add one a v) : v = one := Subtype.ext <| by
  obtain ⟨h, k⟩ := h
  rw [← k]; simp only [one, one_mul] at h ⊢; exact div_self h
theorem light' {a v : I} (h : add a one v) : v = one := light ((commutative _ _ _).mp h)
/-- Nothing can be added to the speed of light, except for its opposite. -/
theorem light_at {a : I} (h : a ≠ minus) : add one a one := by
  have h : 1 + 1 * a.1 ≠ 0 := fun k => h (Subtype.ext (by show a.1 = -1; linarith))
  exact ⟨h, by simp only [one, one_mul] at h ⊢; exact div_self h⟩
theorem opposite (v : I) : ¬ add one minus v := fun h => h.1 (by norm_num [one, minus])
theorem opposite' (v : I) : ¬ add minus one v := fun h => h.1 (by norm_num [one, minus])

theorem leftAbsorbant_where_defined : WhereDefined.LeftAbsorbant add :=
  ⟨one, ⟨zero, one, (neutral one).1⟩, fun _ _ => light⟩
theorem rightAbsorbant_where_defined : WhereDefined.RightAbsorbant add :=
  ⟨one, ⟨zero, one, (neutral one).2⟩, fun _ _ => light'⟩
theorem absorbant_where_defined : WhereDefined.Absorbant add :=
  ⟨one, ⟨zero, one, .inl (neutral one).2⟩, fun _ _ h => h.elim light' light⟩
theorem not_leftAbsorbant : ¬ LeftAbsorbant add := fun ⟨z, h⟩ => by
  have : z = one := light' (h one)
  subst this; exact opposite _ (h minus)
theorem not_rightAbsorbant : ¬ RightAbsorbant add := fun ⟨z, h⟩ =>
  not_leftAbsorbant ⟨z, fun a => (commutative _ _ _).mp (h a)⟩
theorem not_absorbant : ¬ Absorbant add := fun ⟨z, h⟩ => not_leftAbsorbant ⟨z, fun a => (h a).2⟩
theorem not_closed : ¬ Closed add := fun h => by obtain ⟨c, h⟩ := h one minus; exact opposite c h
theorem not_weaklyInversible : ¬ WeaklyInversible add := fun ⟨e, h, k⟩ => by
  have : e = zero := h.elim (fun h => wellDefined _ _ _ _ _ _ rfl rfl (neutral e).1 (h zero))
    fun h => wellDefined _ _ _ _ _ _ rfl rfl (neutral e).2 (h zero)
  subst this
  obtain ⟨b, h, _⟩ := k one; exact ne (light h).symm
theorem not_inversible : ¬ Inversible add := fun ⟨e, h, k⟩ =>
  not_weaklyInversible ⟨e, .inl fun a => (h a).2, k⟩
theorem not_leftInversible : ¬ LeftInversible add := fun ⟨e, h, k⟩ => by
  obtain rfl := only h; obtain ⟨b, h⟩ := k one; exact ne (light' h).symm
theorem not_rightInversible : ¬ RightInversible add := fun ⟨e, h, k⟩ => by
  obtain rfl := only h; obtain ⟨b, h⟩ := k one; exact ne (light h).symm
theorem back {a x y : I} (h : add a x y) (k : add y a a) (n : a.1 ^ 2 ≠ 1) : x.1 = -a.1 := by
  obtain ⟨h0, h⟩ := h
  obtain ⟨k0, k⟩ := k
  have n' : 1 - a.1 ^ 2 ≠ 0 := fun e => n (by linarith)
  have y0 : y.1 = 0 := by
    rw [div_eq_iff k0] at k
    exact (mul_eq_zero.mp (by linear_combination k : y.1 * (1 - a.1 ^ 2) = 0)).resolve_right n'
  rw [y0, div_eq_zero_iff] at h
  linarith [h.resolve_right h0]
theorem own (a : I) (h : a.1 ^ 2 = 1) : add a a a := by
  have h : a.1 * a.1 = 1 := by rw [← sq]; exact h
  refine ⟨by rw [h]; norm_num, ?_⟩; rw [h]; ring
/-- a and −a, or a itself for the speed of light. -/
theorem uniquelyRegular : UniquelyRegular add := fun a => by
  by_cases h : a.1 ^ 2 = 1
  · refine ⟨a, ⟨⟨a, own a h, own a h⟩, a, own a h, own a h⟩, fun x ⟨_, y, k, l⟩ => ?_⟩
    have all : ∀ {b v : I}, add a b v → v = a := fun {b v} m => by
      rcases mul_eq_zero.mp (by linear_combination h : (a.1 - 1) * (a.1 + 1) = 0) with e | e
      · obtain rfl : a = one := Subtype.ext (sub_eq_zero.mp e)
        exact light m
      · obtain ⟨m, k⟩ := m
        refine Subtype.ext ?_
        rw [← k, div_eq_iff m]; linear_combination -b.1 * h
    obtain rfl := all ((commutative _ _ _).mp k)
    exact all l
  · have n : 1 + a.1 * -a.1 ≠ 0 := fun e => h (by linarith)
    have n' : 1 + -a.1 * a.1 ≠ 0 := fun e => h (by linarith)
    refine ⟨⟨-a.1, by linarith [a.2.2], by linarith [a.2.1]⟩, ⟨⟨zero, ⟨n, by simp [zero]⟩, (neutral a).2⟩,
      zero, ⟨n', by simp [zero]⟩, (neutral _).2⟩, fun x ⟨⟨y, k, l⟩, _⟩ => Subtype.ext (back k l h)⟩
theorem regular : Regular add := fun a => by
  obtain ⟨x, ⟨⟨y, h⟩, _⟩, _⟩ := uniquelyRegular a; exact ⟨x, y, h⟩
theorem ne_minus : one ≠ minus := fun h => by have := congrArg Subtype.val h; norm_num [one, minus] at this
theorem ne_minus' : zero ≠ minus := fun h => by have := congrArg Subtype.val h; norm_num [zero, minus] at this
theorem not_leftCancellative : ¬ LeftCancellative add := fun h =>
  ne (h one one zero one (light_at ne_minus) (light_at ne_minus'))
theorem not_rightCancellative : ¬ RightCancellative add := fun h =>
  ne (h one one zero one (light_at ne_minus) ((commutative _ _ _).mp (light_at ne_minus')))
theorem not_centerless : ¬ Centerless add := fun ⟨_, _, h⟩ =>
  ne ((h one fun a v => commutative one a v).trans (h zero fun a v => commutative zero a v).symm)
theorem not_anticommutative : ¬ Anticommutative add := fun ⟨e, h, k⟩ => by
  obtain rfl := only h
  obtain ⟨x, y, h, _, l⟩ := k one one
  obtain rfl := light h; exact ne (light l).symm
theorem not_leftAnticommutative : ¬ LeftAnticommutative add := fun ⟨e, h, k⟩ => by
  obtain rfl := only h; obtain ⟨c, ⟨l, _⟩, _⟩ := k one; exact ne (light l).symm
theorem not_rightAnticommutative : ¬ RightAnticommutative add := fun ⟨e, h, k⟩ => by
  obtain rfl := only h; obtain ⟨c, ⟨l, _⟩, _⟩ := k one; exact ne (light l).symm
theorem twice : ¬ add slow slow slow := fun h => by
  have := h.2; norm_num [slow] at this
theorem not_idempotent : ¬ Idempotent add := fun h => twice (h slow)
theorem not_conservative : ¬ Conservative add := fun h => (h slow slow).elim (twice) (twice)
theorem at_one : add one one one := light_at ne_minus
theorem not_unipotent : ¬ Unipotent add := fun h => ne <|
  wellDefined _ _ _ _ _ _ rfl rfl ((h one zero one).mp at_one) (neutral zero).1
theorem not_periodic : ¬ Periodic add := fun ⟨e, h, k⟩ => by
  obtain rfl := only h
  obtain ⟨n, k⟩ := k one
  have : ∀ n v, Power add one n v → v = one := fun n v k => by
    cases n with
    | zero => exact k
    | succ n => obtain ⟨y, _, k⟩ := k; exact light' k
  exact ne (this n _ k).symm
theorem not_leftZeropotent : ¬ LeftZeropotent add := fun h => ne <| by
  have := (h zero one one).mp ⟨zero, (neutral zero).1, (neutral one).1⟩
  exact wellDefined _ _ _ _ _ _ rfl rfl this (neutral zero).1
theorem not_rightZeropotent : ¬ RightZeropotent add := fun h => ne <| by
  have := (h zero one one).mp ⟨zero, (neutral zero).1, (neutral one).2⟩
  exact wellDefined _ _ _ _ _ _ rfl rfl this (neutral zero).1
theorem not_leftUnar : ¬ LeftUnar add := fun h => ne <|
  wellDefined _ _ _ _ _ _ rfl rfl ((h zero one zero one).mp (neutral one).2) (neutral zero).1
theorem not_rightUnar : ¬ RightUnar add := fun h => ne <|
  wellDefined _ _ _ _ _ _ rfl rfl ((h zero one zero one).mp (neutral one).1) (neutral zero).1
theorem not_leftZero : ¬ LeftZero add := fun h => opposite _ (h one minus)
theorem not_rightZero : ¬ RightZero add := fun h => opposite _ (h one minus)
theorem not_central : ¬ Central add := fun h => by
  obtain ⟨x, _, k, _⟩ := h one minus zero; exact opposite _ k
theorem not_leftAutodistributive : ¬ LeftAutodistributive add := fun h => by
  -- 1/2 + (0 + 0) is 1/2, and (1/2 + 0) + (1/2 + 0) is not
  obtain ⟨x, y, k, l, m⟩ := (h slow zero zero slow).mp ⟨zero, (neutral zero).1, (neutral slow).1⟩
  obtain rfl := wellDefined _ _ _ _ _ _ rfl rfl k (neutral slow).1
  obtain rfl := wellDefined _ _ _ _ _ _ rfl rfl l (neutral slow).1
  exact twice m
theorem not_rightAutodistributive : ¬ RightAutodistributive add := fun h => by
  obtain ⟨x, y, k, l, m⟩ := (h slow zero zero slow).mp ⟨zero, (neutral zero).1, (neutral slow).2⟩
  obtain rfl := wellDefined _ _ _ _ _ _ rfl rfl k (neutral slow).2
  obtain rfl := wellDefined _ _ _ _ _ _ rfl rfl l (neutral slow).2
  exact twice m
theorem not_leftDivisible : ¬ LeftDivisible add := fun h => by
  obtain ⟨x, k, _⟩ := h one zero; exact ne (light' k).symm
theorem not_rightDivisible : ¬ RightDivisible add := fun h => by
  obtain ⟨x, k, _⟩ := h one zero; exact ne (light k).symm

end Odbas.Speeds
