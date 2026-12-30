import Mathlib.Algebra.Field.Basic
import Odbas.NearMisses
import Odbas.Octonions

/-! Multiplication and division with 0 left aside, where every other element has an inverse. -/

namespace Odbas.ExceptZero

/-- What ℚ, ℝ, ℂ, ℍ and 𝕆 have in common: being associative is more than is needed. -/
structure Inverses (K : Type u) [MulZeroOneClass K] [Inv K] : Prop where
  one_ne : (1 : K) ≠ 0
  product_ne {a b : K} : a ≠ 0 → b ≠ 0 → a * b ≠ 0
  mul_inv {a : K} : a ≠ 0 → a * a⁻¹ = 1
  inv_mul {a : K} : a ≠ 0 → a⁻¹ * a = 1
  inv_ne {a : K} : a ≠ 0 → a⁻¹ ≠ 0
  inv_inv (a : K) : a⁻¹⁻¹ = a
  mul_inv_left {a : K} : a ≠ 0 → ∀ b, a * (a⁻¹ * b) = b
  inv_mul_left {a : K} : a ≠ 0 → ∀ b, a⁻¹ * (a * b) = b
  mul_inv_right {a : K} : a ≠ 0 → ∀ b, b * a * a⁻¹ = b
  inv_mul_right {a : K} : a ≠ 0 → ∀ b, b * a⁻¹ * a = b

theorem ofField {K : Type u} [GroupWithZero K] : Inverses K where
  one_ne := one_ne_zero
  product_ne := mul_ne_zero
  mul_inv := mul_inv_cancel₀
  inv_mul := inv_mul_cancel₀
  inv_ne := inv_ne_zero
  inv_inv := _root_.inv_inv
  mul_inv_left h := mul_inv_cancel_left₀ h
  inv_mul_left h := inv_mul_cancel_left₀ h
  mul_inv_right h := fun b => mul_inv_cancel_right₀ h b
  inv_mul_right h := fun b => inv_mul_cancel_right₀ h b

theorem octonion_inv_ne {a : Octonion} (h : a ≠ 0) : a⁻¹ ≠ 0 := fun e => by
  have := Hypercomplex.mul_inv h; rw [e, mul_zero] at this; exact zero_ne_one this

theorem ofOctonion : Inverses Octonion where
  one_ne := one_ne_zero
  product_ne := mul_ne_zero
  mul_inv := Hypercomplex.mul_inv
  inv_mul := Hypercomplex.inv_mul
  inv_ne := octonion_inv_ne
  inv_inv a := by
    rcases eq_or_ne a 0 with rfl | h
    · simp [Hypercomplex.inv_eq]
    · refine mul_left_cancel₀ (octonion_inv_ne h) ?_
      rw [Hypercomplex.mul_inv (octonion_inv_ne h), Hypercomplex.inv_mul h]
  mul_inv_left h := Hypercomplex.mul_div_left Octonion.leftAlternative h
  inv_mul_left h := Hypercomplex.div_mul_left Octonion.leftAlternative h
  mul_inv_right h := Hypercomplex.mul_div Octonion.rightAlternative h
  inv_mul_right h := Hypercomplex.div_mul Octonion.rightAlternative h

section
variable {K : Type u} [MulZeroOneClass K] [Inv K] (i : Inverses K)
include i

/-! ### a × b -/

theorem left {a b c : K} (h : a ≠ 0) (e : a * b = a * c) : b = c := by
  rw [← i.inv_mul_left h b, e, i.inv_mul_left h]
theorem right {a b c : K} (h : a ≠ 0) (e : b * a = c * a) : b = c := by
  rw [← i.mul_inv_right h b, e, i.mul_inv_right h]

theorem mul_leftCancellative : Binary.Except.LeftCancellative ((· * ·) : K → K → K) 0 :=
  fun _ _ _ h _ _ e => left i h e
theorem mul_rightCancellative : Binary.Except.RightCancellative ((· * ·) : K → K → K) 0 :=
  fun _ _ _ h _ _ e => right i h e
theorem mul_leftDivisible : Binary.Except.LeftDivisible ((· * ·) : K → K → K) 0 :=
  fun a b h _ => ⟨b * a⁻¹, i.inv_mul_right h b, fun x e => by
    rw [← e]; exact (i.mul_inv_right h x).symm⟩
theorem mul_rightDivisible : Binary.Except.RightDivisible ((· * ·) : K → K → K) 0 :=
  fun a b h _ => ⟨a⁻¹ * b, i.mul_inv_left h b, fun x e => by
    rw [← e]; exact (i.inv_mul_left h x).symm⟩

/-! ### a / b -/

abbrev over (a b c : K) : Prop := b ≠ 0 ∧ a * b⁻¹ = c

theorem over_regular : Partial.Except.Regular (over : K → K → K → Prop) 0 := fun a h =>
  ⟨a⁻¹, a * a, ⟨i.inv_ne h, by rw [i.inv_inv]⟩, h, i.mul_inv_right h a⟩
theorem over_uniquelyRegular : Partial.Except.UniquelyRegular (over : K → K → K → Prop) 0 :=
  fun a h => ⟨a⁻¹, ⟨⟨a * a, ⟨i.inv_ne h, by rw [i.inv_inv]⟩, h, i.mul_inv_right h a⟩,
    a⁻¹ * a⁻¹, ⟨h, rfl⟩, i.inv_ne h, by rw [i.inv_inv, i.inv_mul_right h]⟩, by
    rintro x ⟨⟨_, ⟨_, rfl⟩, _, e⟩, _⟩
    have : a * x⁻¹ = a * a := right i (i.inv_ne h) (by rw [e, i.mul_inv_right h])
    rw [← left i h this, i.inv_inv]⟩
theorem over_leftCancellative : Partial.Except.LeftCancellative (over : K → K → K → Prop) 0 := by
  rintro a b c x h _ _ ⟨_, e⟩ ⟨_, f⟩
  rw [← i.inv_inv b, left i h (e.trans f.symm), i.inv_inv]
theorem over_leftDivisible : Partial.Except.LeftDivisible (over : K → K → K → Prop) 0 :=
  fun a b h _ => ⟨b * a, ⟨h, i.mul_inv_right h b⟩, fun x ⟨_, e⟩ => by
    rw [← e]; exact (i.inv_mul_right h x).symm⟩
theorem over_rightDivisible : Partial.Except.RightDivisible (over : K → K → K → Prop) 0 :=
  fun a b h k => ⟨(a⁻¹ * b)⁻¹, ⟨i.inv_ne (i.product_ne (i.inv_ne h) k), by
    rw [i.inv_inv]; exact i.mul_inv_left h b⟩, fun x ⟨_, e⟩ => by
    rw [← e, i.inv_mul_left h, i.inv_inv]⟩

/-! ### a \ b -/

abbrev under (a b c : K) : Prop := a ≠ 0 ∧ a⁻¹ * b = c

theorem inv_one : (1 : K)⁻¹ = 1 := by have := i.mul_inv i.one_ne; rwa [one_mul] at this
theorem under_regular : Partial.Except.Regular (under : K → K → K → Prop) 0 := fun a h =>
  ⟨a, 1, ⟨h, i.inv_mul h⟩, i.one_ne, by rw [inv_one i, one_mul]⟩
theorem under_uniquelyRegular : Partial.Except.UniquelyRegular (under : K → K → K → Prop) 0 :=
  fun a h => by
    have ok : ∃ y, under a a y ∧ under y a a :=
      ⟨1, ⟨h, i.inv_mul h⟩, i.one_ne, by rw [inv_one i, one_mul]⟩
    refine ⟨a, ⟨ok, ok⟩, ?_⟩
    rintro x ⟨⟨_, ⟨_, rfl⟩, _, e⟩, _⟩
    have : (a⁻¹ * x)⁻¹ = 1 := right i h (e.trans (one_mul a).symm)
    have : a⁻¹ * x = 1 := by rw [← i.inv_inv (a⁻¹ * x), this, inv_one i]
    exact left i (i.inv_ne h) (this.trans (i.inv_mul h).symm)
theorem under_rightCancellative :
    Partial.Except.RightCancellative (under : K → K → K → Prop) 0 := by
  rintro a b c x h _ _ ⟨_, e⟩ ⟨_, f⟩
  rw [← i.inv_inv b, right i h (e.trans f.symm), i.inv_inv]
theorem under_rightDivisible : Partial.Except.RightDivisible (under : K → K → K → Prop) 0 :=
  fun a b h _ => ⟨a * b, ⟨h, i.inv_mul_left h b⟩, fun x ⟨_, e⟩ => by
    rw [← e]; exact (i.mul_inv_left h x).symm⟩
theorem under_leftDivisible : Partial.Except.LeftDivisible (under : K → K → K → Prop) 0 :=
  fun a b h k => ⟨(b * a⁻¹)⁻¹, ⟨i.inv_ne (i.product_ne k (i.inv_ne h)), by
    rw [i.inv_inv]; exact i.inv_mul_right h b⟩, fun x ⟨_, e⟩ => by
    rw [← e, i.mul_inv_right h, i.inv_inv]⟩
end

/-! ### What is also true of 𝕊, where a non-zero product can be 0 -/

section
variable {K : Type u} [MulZeroOneClass K] [Inv K]
  (one : (1 : K) ≠ 0) (l : ∀ a : K, a ≠ 0 → a * a⁻¹ = 1) (r : ∀ a : K, a ≠ 0 → a⁻¹ * a = 1)

include l r in
theorem mul_inversible : Binary.Except.Inversible ((· * ·) : K → K → K) 0 :=
  ⟨1, fun a => ⟨mul_one a, one_mul a⟩, fun a h => ⟨a⁻¹, l a h, r a h⟩⟩
include r in
theorem mul_leftInversible : Binary.Except.LeftInversible ((· * ·) : K → K → K) 0 :=
  ⟨1, fun a => ⟨mul_one a, one_mul a⟩, fun a h => ⟨a⁻¹, r a h⟩⟩
include l in
theorem mul_rightInversible : Binary.Except.RightInversible ((· * ·) : K → K → K) 0 :=
  ⟨1, fun a => ⟨mul_one a, one_mul a⟩, fun a h => ⟨a⁻¹, l a h⟩⟩
include l r in
theorem mul_weaklyInversible : Binary.Except.WeaklyInversible ((· * ·) : K → K → K) 0 :=
  ⟨1, .inl fun a _ => one_mul a, fun a h => ⟨a⁻¹, l a h, r a h⟩⟩

theorem over_closed : Partial.Except.Closed (over : K → K → K → Prop) 0 := fun _ _ _ h => ⟨_, h, rfl⟩
theorem under_closed : Partial.Except.Closed (under : K → K → K → Prop) 0 :=
  fun _ _ h _ => ⟨_, h, rfl⟩
include one l in
theorem over_weaklyInversible : Partial.Except.WeaklyInversible (over : K → K → K → Prop) 0 :=
  ⟨1, .inr fun a _ => ⟨one, by
      have := l 1 one; rw [one_mul] at this; rw [this, mul_one]⟩,
    fun a h => ⟨a, ⟨h, l a h⟩, h, l a h⟩⟩
include one r in
theorem under_weaklyInversible : Partial.Except.WeaklyInversible (under : K → K → K → Prop) 0 :=
  ⟨1, .inl fun a _ => ⟨one, by
      have := r 1 one; rw [mul_one] at this; rw [this, one_mul]⟩,
    fun a h => ⟨a, ⟨h, r a h⟩, h, r a h⟩⟩
include l in
theorem over_unipotent : Partial.WhereDefined.Unipotent (over : K → K → K → Prop) :=
  fun a b _ _ ⟨h, e⟩ ⟨k, f⟩ => e.symm.trans ((l a h).trans ((l b k).symm.trans f))
include r in
theorem under_unipotent : Partial.WhereDefined.Unipotent (under : K → K → K → Prop) :=
  fun a b _ _ ⟨h, e⟩ ⟨k, f⟩ => e.symm.trans ((r a h).trans ((r b k).symm.trans f))
include one in
theorem over_leftAbsorbant : Partial.WhereDefined.LeftAbsorbant (over : K → K → K → Prop) :=
  ⟨0, ⟨1, _, one, rfl⟩, fun _ _ ⟨_, e⟩ => e.symm.trans (zero_mul _)⟩
include one in
theorem under_rightAbsorbant : Partial.WhereDefined.RightAbsorbant (under : K → K → K → Prop) :=
  ⟨0, ⟨1, _, one, rfl⟩, fun _ _ ⟨_, e⟩ => e.symm.trans (mul_zero _)⟩
end

/-- `/` is `over`. -/
theorem div_eq_over {K : Type u} [DivisionRing K] :
    (fun a b c => b ≠ 0 ∧ a / b = c : K → K → K → Prop) = over := by
  funext a b c; rw [over, div_eq_mul_inv]
end Odbas.ExceptZero
