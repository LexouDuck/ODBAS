import Mathlib.Algebra.Quaternion
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Odbas.Generic
import Odbas.Partial

/-! The octonions and the sedenions, which Mathlib does not have.

Each is made of pairs of the previous numbers, by the same construction that makes ℂ from ℝ and
ℍ from ℂ (Cayley and Dickson's). Each time, multiplication loses a property: it is no longer
commutative in ℍ, associative in 𝕆, nor alternative in 𝕊.

What does not depend on the number of parts is proved here once, for all of these numbers. -/

namespace Odbas

/-- What ℍ, 𝕆 and 𝕊 have in common: `a* = 2 Re(a) − a`, and `a a* = |a|²`. -/
class Hypercomplex (A : Type*) extends NonAssocRing A, StarRing A, Module ℝ A, Nontrivial A where
  scale_left (r : ℝ) (a b : A) : (r • a) * b = r • (a * b)
  scale_right (r : ℝ) (a b : A) : a * (r • b) = r • (a * b)
  star_smul (r : ℝ) (a : A) : star (r • a) = r • star a
  /-- Twice the real part. -/
  trace : A → ℝ
  /-- The sum of the squares of the parts. -/
  normSq : A → ℝ
  star_eq (a : A) : star a = trace a • 1 - a
  mul_star (a : A) : a * star a = normSq a • 1
  normSq_nonneg (a : A) : 0 ≤ normSq a
  eq_zero (a : A) : normSq a = 0 → a = 0

/-- A pair of numbers `a + b ℓ`, where ℓ² = −1. -/
@[ext] structure Pairs (A : Type*) where
  fst : A
  snd : A

/-- 𝕆: 8 real numbers, as a pair of quaternions. -/
abbrev Octonion : Type := Pairs (Quaternion ℝ)
/-- 𝕊: 16 real numbers, as a pair of octonions. -/
abbrev Sedenion : Type := Pairs Octonion

namespace Pairs
variable {A : Type*} [Hypercomplex A]

instance : Zero (Pairs A) := ⟨⟨0, 0⟩⟩
instance : One (Pairs A) := ⟨⟨1, 0⟩⟩
instance : Add (Pairs A) := ⟨fun a b => ⟨a.1 + b.1, a.2 + b.2⟩⟩
instance : Neg (Pairs A) := ⟨fun a => ⟨-a.1, -a.2⟩⟩
instance : Sub (Pairs A) := ⟨fun a b => ⟨a.1 - b.1, a.2 - b.2⟩⟩

@[simp] theorem fst_zero : (0 : Pairs A).1 = 0 := rfl
@[simp] theorem snd_zero : (0 : Pairs A).2 = 0 := rfl
@[simp] theorem fst_one : (1 : Pairs A).1 = 1 := rfl
@[simp] theorem snd_one : (1 : Pairs A).2 = 0 := rfl
@[simp] theorem fst_add (a b : Pairs A) : (a + b).1 = a.1 + b.1 := rfl
@[simp] theorem snd_add (a b : Pairs A) : (a + b).2 = a.2 + b.2 := rfl
@[simp] theorem fst_neg (a : Pairs A) : (-a).1 = -a.1 := rfl
@[simp] theorem snd_neg (a : Pairs A) : (-a).2 = -a.2 := rfl
@[simp] theorem fst_sub (a b : Pairs A) : (a - b).1 = a.1 - b.1 := rfl
@[simp] theorem snd_sub (a b : Pairs A) : (a - b).2 = a.2 - b.2 := rfl

instance : Mul (Pairs A) :=
  ⟨fun a b => ⟨a.1 * b.1 - star b.2 * a.2, b.2 * a.1 + a.2 * star b.1⟩⟩
instance : Star (Pairs A) := ⟨fun a => ⟨star a.1, -a.2⟩⟩

@[simp] theorem fst_mul (a b : Pairs A) : (a * b).1 = a.1 * b.1 - star b.2 * a.2 := rfl
@[simp] theorem snd_mul (a b : Pairs A) : (a * b).2 = b.2 * a.1 + a.2 * star b.1 := rfl
@[simp] theorem fst_star (a : Pairs A) : (star a).1 = star a.1 := rfl
@[simp] theorem snd_star (a : Pairs A) : (star a).2 = -a.2 := rfl

instance : NonAssocRing (Pairs A) where
  add_assoc a b c := by ext <;> simp [add_assoc]
  zero_add a := by ext <;> simp
  add_zero a := by ext <;> simp
  add_comm a b := by ext <;> simp [add_comm]
  neg_add_cancel a := by ext <;> simp
  sub_eq_add_neg a b := by ext <;> simp [sub_eq_add_neg]
  nsmul := nsmulRec
  zsmul := zsmulRec
  left_distrib a b c := by ext <;> simp [mul_add, add_mul] <;> abel
  right_distrib a b c := by ext <;> simp [mul_add, add_mul] <;> abel
  zero_mul a := by ext <;> simp
  mul_zero a := by ext <;> simp
  one_mul a := by ext <;> simp
  mul_one a := by ext <;> simp

instance : StarRing (Pairs A) where
  star_involutive a := by ext <;> simp
  star_mul a b := by ext <;> simp [sub_eq_add_neg, add_comm]
  star_add a b := by ext <;> simp [add_comm]

instance : SMul ℝ (Pairs A) := ⟨fun r a => ⟨r • a.1, r • a.2⟩⟩
@[simp] theorem fst_smul (r : ℝ) (a : Pairs A) : (r • a).1 = r • a.1 := rfl
@[simp] theorem snd_smul (r : ℝ) (a : Pairs A) : (r • a).2 = r • a.2 := rfl

end Pairs

noncomputable instance : Hypercomplex (Quaternion ℝ) where
  scale_left := smul_mul_assoc
  scale_right := mul_smul_comm
  star_smul r a := by ext <;> simp
  trace a := 2 * a.re
  normSq a := Quaternion.normSq a
  star_eq a := by ext <;> simp; ring
  mul_star a := by rw [Quaternion.self_mul_star]; ext <;> simp
  normSq_nonneg a := Quaternion.normSq_nonneg
  eq_zero a := Quaternion.normSq_eq_zero.mp

namespace Hypercomplex
variable {A : Type*} [Hypercomplex A]

theorem star_mul_eq (a : A) : star a * a = normSq a • 1 := by
  rw [← mul_star, star_eq, sub_mul, mul_sub, scale_left, scale_right, one_mul, mul_one]

noncomputable instance : Hypercomplex (Pairs A) where
  one_smul a := by ext <;> simp
  mul_smul r s a := by ext <;> simp [SemigroupAction.mul_smul]
  smul_zero r := by ext <;> simp
  zero_smul a := by ext <;> simp
  smul_add r a b := by ext <;> simp
  add_smul r s a := by ext <;> simp [_root_.add_smul]
  exists_pair_ne := ⟨0, 1, fun h => zero_ne_one (congrArg Pairs.fst h)⟩
  scale_left r a b := by ext <;> simp [scale_left, scale_right, smul_sub]
  scale_right r a b := by ext <;> simp [scale_left, scale_right, star_smul, smul_sub]
  star_smul r a := by ext <;> simp [star_smul]
  trace a := trace a.1
  normSq a := normSq a.1 + normSq a.2
  star_eq a := by ext <;> simp [star_eq]
  mul_star a := by ext <;> simp [mul_star, star_mul_eq, _root_.add_smul]
  normSq_nonneg a := add_nonneg (normSq_nonneg _) (normSq_nonneg _)
  eq_zero a h := by
    have h1 := normSq_nonneg a.1
    have h2 := normSq_nonneg a.2
    ext
    · exact eq_zero _ (by linarith)
    · exact eq_zero _ (by linarith)

theorem real_injective {r s : ℝ} (h : r • (1 : A) = s • 1) : r = s :=
  smul_left_injective ℝ one_ne_zero h
theorem normSq_ne {a : A} (h : a ≠ 0) : normSq a ≠ 0 := fun e => h (eq_zero a e)
theorem square (a : A) : a * a = trace a • a - normSq a • 1 := by
  rw [← mul_star, star_eq, mul_sub, scale_right, mul_one, sub_sub_cancel]

/-! ### Multiplication -/

/-- The numbers `p a + q` are multiplied as in ℂ, so the powers of `a` are too. -/
def Along (a x : A) : Prop := ∃ p q : ℝ, x = p • a + q • 1
theorem along_mul {a x : A} (h : Along a x) : Along a (x * a) := by
  obtain ⟨p, q, rfl⟩ := h
  refine ⟨p * trace a + q, -(p * normSq a), ?_⟩
  rw [add_mul, scale_left, scale_left, one_mul, square]; module
theorem along_self (a : A) : Along a a := ⟨1, 0, by simp⟩
theorem along_star (a : A) : Along a (star a) := ⟨-1, trace a, by rw [star_eq]; module⟩
theorem along_assoc {a x y z : A} (hx : Along a x) (hy : Along a y) (hz : Along a z) :
    x * (y * z) = x * y * z := by
  obtain ⟨p, q, rfl⟩ := hx
  obtain ⟨r, s, rfl⟩ := hy
  obtain ⟨t, u, rfl⟩ := hz
  simp only [add_mul, mul_add, scale_left, scale_right, one_mul, mul_one, square, mul_sub, sub_mul]
  module
theorem along_power (a : A) (n : ℕ) : Along a (Binary.power (· * ·) a n) := by
  induction n with
  | zero => exact along_self a
  | succ n ih => exact along_mul ih
theorem powerAssociative : Binary.PowerAssociative ((· * ·) : A → A → A) := fun a m n => by
  induction n with
  | zero => rfl
  | succ n ih =>
    exact (along_assoc (along_power a m) (along_power a n) (along_self a)).trans (congrArg (· * a) ih)
theorem along_ne {a x : A} (h : Along a x) (ha : a ≠ 0) (hx : x ≠ 0) : x * a ≠ 0 := fun e => by
  have := along_assoc h (along_self a) (along_star a)
  rw [e, zero_mul, mul_star, scale_right, mul_one] at this
  exact (smul_ne_zero (normSq_ne ha) hx) this
theorem jordanIdentity (h : Binary.Flexible ((· * ·) : A → A → A)) :
    Binary.JordanIdentity ((· * ·) : A → A → A) := fun a b => by
  have h : a * b * a = a * (b * a) := h a b
  show a * b * (a * a) = a * (b * (a * a))
  simp only [square, mul_sub, scale_right, mul_one, h]

/-! ### Division -/

variable {B : Type*} [Hypercomplex B]
noncomputable instance : Inv (Pairs B) := ⟨fun a => (normSq a)⁻¹ • star a⟩
/-- `a / b` is `a × b⁻¹`. The other choice, `b⁻¹ × a`, is not the same number. -/
noncomputable instance : Div (Pairs B) := ⟨fun a b => a * b⁻¹⟩
/-- `a ÷ b` is defined, and is `c`. -/
abbrev div (a b c : Pairs B) : Prop := b ≠ 0 ∧ a / b = c

theorem inv_eq (a : Pairs B) : a⁻¹ = (normSq a)⁻¹ • star a := rfl
theorem div_eq (a b : Pairs B) : a / b = a * b⁻¹ := rfl
theorem mul_inv {a : Pairs B} (h : a ≠ 0) : a * a⁻¹ = 1 := by
  rw [inv_eq, scale_right, mul_star, smul_smul, inv_mul_cancel₀ (normSq_ne h), one_smul]
theorem inv_mul {a : Pairs B} (h : a ≠ 0) : a⁻¹ * a = 1 := by
  rw [inv_eq, scale_left, star_mul_eq, smul_smul, inv_mul_cancel₀ (normSq_ne h), one_smul]
theorem inv_one : (1 : Pairs B)⁻¹ = 1 := by
  have := mul_inv (B := B) one_ne_zero; rwa [one_mul] at this
theorem div_one (a : Pairs B) : a / 1 = a := by rw [div_eq, inv_one, mul_one]
theorem div_self {a : Pairs B} (h : a ≠ 0) : a / a = 1 := mul_inv h
theorem zero_div (a : Pairs B) : 0 / a = 0 := zero_mul _
theorem regular : Binary.Regular ((· * ·) : Pairs B → Pairs B → Pairs B) := fun a => by
  rcases eq_or_ne a 0 with rfl | h
  · exact ⟨0, by simp⟩
  · exact ⟨a⁻¹, by simp only [mul_inv h, one_mul]⟩
theorem nonZeroInversible :
    Pair.NonZeroInversible ((· + ·) : Pairs B → Pairs B → Pairs B) (· * ·) :=
  ⟨0, 1, zero_ne_one, fun a => ⟨zero_add a, add_zero a⟩, fun a => ⟨one_mul a, mul_one a⟩,
    fun a h => ⟨a⁻¹, mul_inv h, inv_mul h⟩⟩

/-- A real number, among the others. -/
def real (r : ℝ) : Pairs B := r • 1
theorem real_eq (r s : ℝ) : real (B := B) r = real s ↔ r = s :=
  ⟨real_injective, fun h => h ▸ rfl⟩
theorem real_eq_zero (r : ℝ) : real (B := B) r = 0 ↔ r = 0 := by simp [real]
theorem real_zero (r : ℝ) : real (B := B) r ≠ 0 ↔ r ≠ 0 := (real_eq_zero r).not
theorem real_mul (r s : ℝ) : real (B := B) r * real s = real (r * s) := by
  rw [real, scale_left, one_mul, real, real, smul_smul]
theorem real_div {r s : ℝ} (h : s ≠ 0) : real (B := B) r / real s = real (r / s) := by
  have hs := (real_zero (B := B) s).mpr h
  have inv : (real (B := B) s)⁻¹ = real s⁻¹ := by
    have h1 : real (B := B) s⁻¹ * (real s * (real s)⁻¹) = real s⁻¹ := by rw [mul_inv hs, mul_one]
    rwa [real, real, scale_left, one_mul, scale_left, smul_smul, one_mul, inv_mul_cancel₀ h,
      one_smul] at h1
  rw [div_eq, inv, real_mul, div_eq_mul_inv]
theorem square_ne : real (B := B) 2 * real 2 ≠ real 2 := by
  rw [real_mul, ne_eq, real_eq]; norm_num
theorem two_ne : (1 : Pairs B) + 1 ≠ 0 := fun h => by
  have : real (B := B) (1 + 1) = 0 := by rw [real, add_smul, one_smul]; exact h
  rw [real_eq_zero] at this; norm_num at this
theorem nsmul_ne (n : ℕ) : (n + 1) • (1 : Pairs B) ≠ 0 := by
  rw [← Nat.cast_smul_eq_nsmul ℝ]
  exact smul_ne_zero (Nat.cast_ne_zero.mpr n.succ_ne_zero) one_ne_zero
/-- Between real numbers, ÷ is that of ℝ. -/
theorem div_real (r s : ℝ) (c : Pairs B) : div (real r) (real s) c ↔ s ≠ 0 ∧ real (r / s) = c := by
  rw [div, real_zero]
  exact and_congr_right fun h => by rw [real_div h]

section
open Partial
theorem no (a c : Pairs B) : ¬ div a 0 c := fun h => h.1 rfl
theorem at_one (a : Pairs B) : div a 1 a := ⟨one_ne_zero, div_one a⟩
theorem rightUnital : RightUnital (div : Pairs B → _) :=
  ⟨1, at_one, fun e h => by
    obtain ⟨h0, h1⟩ := h 1
    rw [div_eq, one_mul] at h1
    rw [← inv_mul h0, h1, one_mul]⟩
theorem wellDefined : WellDefined (div : Pairs B → _) := by
  rintro a b c d x y rfl rfl ⟨_, h⟩ ⟨_, g⟩; exact h.symm.trans g
theorem div_jordanIdentity : JordanIdentity (div : Pairs B → _) := fun a b v => by
  constructor
  · rintro ⟨x, y, ⟨hb, rfl⟩, ⟨ha, rfl⟩, ⟨_, rfl⟩⟩
    refine ⟨_, _, ⟨ha, rfl⟩, ⟨by rw [div_self ha]; exact one_ne_zero, rfl⟩, ?_, ?_⟩
    · rw [div_self ha, div_one]; exact hb
    · rw [div_self ha, div_one, div_one]
  · rintro ⟨x, y, ⟨ha, rfl⟩, ⟨_, rfl⟩, ⟨h, rfl⟩⟩
    rw [div_self ha, div_one] at h
    refine ⟨_, _, ⟨h, rfl⟩, ⟨ha, rfl⟩, by rw [div_self ha]; exact one_ne_zero, ?_⟩
    rw [div_self ha, div_one, div_one]
theorem not_rightAbsorbant : ¬ RightAbsorbant (div : Pairs B → _) := fun ⟨z, h⟩ => by
  obtain ⟨h0, h1⟩ := h 0; rw [zero_div] at h1; exact h0 h1.symm
theorem not_rightDivisible : ¬ RightDivisible (div : Pairs B → _) := fun h => by
  obtain ⟨y, ⟨_, h1⟩, _⟩ := h 0 1; rw [zero_div] at h1; exact zero_ne_one h1
theorem not_rightUnar : ¬ RightUnar (div : Pairs B → _) := fun h =>
  zero_ne_one (((h 1 0 1 0).mp ⟨one_ne_zero, zero_div 1⟩).2.symm.trans (div_one 1))

/-- With zero divisors, `a ÷ b` and `0 ÷ b` can both be 0. -/
theorem not_rightCancellative {a b : Pairs B} (ha : a ≠ 0) (hb : b ≠ 0) (h : a * star b = 0) :
    ¬ RightCancellative (div : Pairs B → _) :=
  fun c => ha (c b a 0 0 ⟨hb, by rw [div_eq, inv_eq, scale_right, h, smul_zero]⟩ ⟨hb, zero_div _⟩)
/-- `(b ÷ a) × a` is `b`, when multiplication is alternative. -/
theorem mul_mul_star (h : Binary.RightAlternative ((· * ·) : Pairs B → Pairs B → Pairs B))
    (a b : Pairs B) : b * a * star a = normSq a • b := by
  have h : b * a * a = b * (a * a) := h a b
  rw [star_eq, mul_sub, scale_right, mul_one, h, square, mul_sub, scale_right, scale_right,
    mul_one, sub_sub_cancel]
theorem mul_star_mul (h : Binary.RightAlternative ((· * ·) : Pairs B → Pairs B → Pairs B))
    (a b : Pairs B) : b * star a * a = normSq a • b := by
  rw [← mul_mul_star h, star_eq, mul_sub, mul_sub, sub_mul, scale_right, scale_right, mul_one,
    mul_one, scale_left]
theorem div_mul (h : Binary.RightAlternative ((· * ·) : Pairs B → Pairs B → Pairs B))
    {a : Pairs B} (ha : a ≠ 0) (b : Pairs B) : b * a⁻¹ * a = b := by
  rw [inv_eq, scale_right, scale_left, mul_star_mul h, smul_smul, inv_mul_cancel₀ (normSq_ne ha),
    one_smul]
theorem mul_div (h : Binary.RightAlternative ((· * ·) : Pairs B → Pairs B → Pairs B))
    {a : Pairs B} (ha : a ≠ 0) (b : Pairs B) : b * a * a⁻¹ = b := by
  rw [inv_eq, scale_right, mul_mul_star h, smul_smul, inv_mul_cancel₀ (normSq_ne ha), one_smul]
theorem div_mul_left (h : Binary.LeftAlternative ((· * ·) : Pairs B → Pairs B → Pairs B))
    {a : Pairs B} (ha : a ≠ 0) (b : Pairs B) : a⁻¹ * (a * b) = b := by
  have h : a * a * b = a * (a * b) := h a b
  rw [inv_eq, scale_left, star_eq, sub_mul, scale_left, one_mul, ← h, square, sub_mul, scale_left,
    scale_left, one_mul, sub_sub_cancel, smul_smul, inv_mul_cancel₀ (normSq_ne ha), one_smul]
theorem mul_div_left (h : Binary.LeftAlternative ((· * ·) : Pairs B → Pairs B → Pairs B))
    {a : Pairs B} (ha : a ≠ 0) (b : Pairs B) : a * (a⁻¹ * b) = b := by
  have h : a * a * b = a * (a * b) := h a b
  rw [inv_eq, scale_left, scale_right, star_eq, sub_mul, mul_sub, scale_left, one_mul, scale_right,
    ← h, square, sub_mul, scale_left, scale_left, one_mul, sub_sub_cancel, smul_smul,
    inv_mul_cancel₀ (normSq_ne ha), one_smul]
theorem rightCancellative (h : Binary.RightAlternative ((· * ·) : Pairs B → Pairs B → Pairs B)) :
    RightCancellative (div : Pairs B → _) := fun a b c x ⟨ha, hb⟩ ⟨_, hc⟩ => by
  rw [← div_mul h ha b, ← div_mul h ha c]
  exact congrArg (· * a) (hb.trans hc.symm)

/-! ### The numbers which are pairs with 0 are like those that the pairs are made of -/

/-- The same number, among those that have twice as many parts. -/
def up (a : A) : Pairs A := ⟨a, 0⟩
theorem up_eq (a b : A) : up a = up b ↔ a = b := ⟨congrArg Pairs.fst, congrArg up⟩
theorem up_mul (a b : A) : up a * up b = up (a * b) := by ext <;> simp [up]
theorem up_div (a b : Pairs B) (c : Pairs (Pairs B)) :
    div (up a) (up b) c ↔ ∃ d, div a b d ∧ up d = c := by
  have h : up a / up b = up (a / b) := by
    have n : normSq (up b) = normSq b := by
      have z : normSq (0 : Pairs B) = 0 :=
        real_injective (A := Pairs B) (by rw [← mul_star, zero_mul, zero_smul])
      exact (congrArg (normSq b + ·) z).trans (add_zero _)
    rw [div_eq, inv_eq, n]; ext <;> simp [up, div_eq, inv_eq]
  have z : up b ≠ 0 ↔ b ≠ 0 := (up_eq b 0).not
  rw [div, h, z]
  exact ⟨fun ⟨h, e⟩ => ⟨_, ⟨h, rfl⟩, e⟩, fun ⟨_, ⟨h, e⟩, g⟩ => ⟨h, e ▸ g⟩⟩
theorem up_leftSemimedial (h : LeftSemimedial (div : Pairs (Pairs B) → _)) :
    LeftSemimedial (div : Pairs B → _) := fun a b c v => by
  simpa [up_div, up_eq] using h (up a) (up b) (up c) (up v)
theorem up_rightSemimedial (h : RightSemimedial (div : Pairs (Pairs B) → _)) :
    RightSemimedial (div : Pairs B → _) := fun a b c v => by
  simpa [up_div, up_eq] using h (up a) (up b) (up c) (up v)

/-! What is refuted by real numbers. -/

theorem not_leftCancellative : ¬ LeftCancellative (div : Pairs B → _) := fun h => by
  have := h (real 0) (real 1) (real 2) (real 0)
  norm_num [div_real, real_eq, and_assoc] at this
theorem not_associative : ¬ Associative (div : Pairs B → _) := fun h => by
  have := h (real 1) (real 1) (real 2) (real (1/2))
  norm_num [div_real, real_eq, and_assoc] at this
theorem not_flexible : ¬ Flexible (div : Pairs B → _) := fun h => by
  have := h (real 2) (real 1) (real 1)
  norm_num [div_real, real_eq, and_assoc] at this
theorem not_leftZeropotent : ¬ LeftZeropotent (div : Pairs B → _) := fun h => by
  have := h (real 1) (real 2) (real 2)
  norm_num [div_real, real_eq, and_assoc] at this
theorem not_leftAutodistributive : ¬ LeftAutodistributive (div : Pairs B → _) := fun h => by
  have := h (real 2) (real 1) (real 1) (real 2)
  norm_num [div_real, real_eq, and_assoc] at this
theorem not_rightAutodistributive : ¬ RightAutodistributive (div : Pairs B → _) := fun h => by
  have := h (real 2) (real 1) (real 1) (real (1/2))
  norm_num [div_real, real_eq, and_assoc] at this
theorem not_leftAlternative : ¬ LeftAlternative (div : Pairs B → _) := fun h => by
  have := h (real 1) (real 2) (real (1/2))
  norm_num [div_real, real_eq, and_assoc] at this
theorem not_rightAlternative : ¬ RightAlternative (div : Pairs B → _) := fun h => by
  have := h (real 2) (real 1) (real (1/4))
  norm_num [div_real, real_eq, and_assoc] at this
theorem not_moufang : ¬ Moufang (div : Pairs B → _) := fun h => by
  have := h (real 2) (real 1) (real 1) (real 4)
  norm_num [div_real, real_eq, real_eq_zero, real_div, and_assoc] at this
theorem not_powerAssociative : ¬ PowerAssociative (div : Pairs B → _) := fun h => by
  have := h (real 2) 0 1 (real (1/2))
  norm_num [div_real, real_eq, and_assoc, Power] at this
end

end Hypercomplex

end Odbas
