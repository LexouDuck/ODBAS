import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Odbas
import Odbas.Radicable
import Odbas.Symmetries

/-! (ℕ, ^) -/

namespace binary.nat.pow
open Odbas Odbas.Binary

theorem closed : Closed Nat.pow := by intros; grind
theorem left_cancellative : ¬ LeftCancellative Nat.pow := fun h => absurd (h 0 1 2) (by decide)
theorem right_cancellative : ¬ RightCancellative Nat.pow := fun h => absurd (h 0 0 1) (by decide)
theorem associative : ¬ Associative Nat.pow := fun h => absurd (h 0 0 0) (by decide)
theorem flexible : ¬ Flexible Nat.pow := fun h => absurd (h 0 0) (by decide)
theorem commutative : ¬ Commutative Nat.pow := fun h => absurd (h 0 1) (by decide)
theorem idempotent : ¬ Idempotent Nat.pow := fun h => absurd (h 0) (by decide)
theorem conservative : ¬ Conservative Nat.pow := fun h => absurd (h 0 0) (by decide)
theorem unipotent : ¬ Unipotent Nat.pow := fun h => absurd (h 0 2) (by decide)
theorem left_zeropotent : ¬ LeftZeropotent Nat.pow := fun h => absurd (h 0 0) (by decide)
theorem right_zeropotent : ¬ RightZeropotent Nat.pow := fun h => absurd (h 2 0) (by decide)
theorem well_defined : WellDefined Nat.pow := by intros; grind
theorem left_unar : ¬ LeftUnar Nat.pow := fun h => absurd (h 0 0 1) (by decide)
theorem right_unar : ¬ RightUnar Nat.pow := fun h => absurd (h 1 0 1) (by decide)
theorem left_zero : ¬ LeftZero Nat.pow := fun h => absurd (h 0 0) (by decide)
theorem right_zero : ¬ RightZero Nat.pow := fun h => absurd (h 0 0) (by decide)
theorem left_autodistributive : ¬ LeftAutodistributive Nat.pow :=
  fun h => absurd (h 0 0 0) (by decide)
theorem right_autodistributive : ¬ RightAutodistributive Nat.pow :=
  fun h => absurd (h 2 2 2) (by decide)
theorem power_associative : ¬ PowerAssociative Nat.pow := fun h => absurd (h 0 0 1) (by decide)
theorem moufang : ¬ Moufang Nat.pow := fun h => absurd (h 0 0 1) (by decide)
theorem left_alternative : ¬ LeftAlternative Nat.pow := fun h => absurd (h 0 0) (by decide)
theorem right_alternative : ¬ RightAlternative Nat.pow := fun h => absurd (h 0 0) (by decide)
theorem left_semimedial : ¬ LeftSemimedial Nat.pow := fun h => absurd (h 0 1 0) (by decide)
theorem right_semimedial : ¬ RightSemimedial Nat.pow := fun h => absurd (h 0 0 1) (by decide)
theorem medial : ¬ Medial Nat.pow := fun h => absurd (h 0 0 1 0) (by decide)
theorem jordan_identity : ¬ JordanIdentity Nat.pow := fun h => absurd (h 2 1) (by decide)
theorem central : ¬ Central Nat.pow := fun h => absurd (h 0 0 0) (by decide)

theorem right_cancellative_except : Binary.Except.RightCancellative Nat.pow 0 :=
  fun _ _ _ h _ _ e =>
  (Nat.pow_left_inj h).mp e

theorem right_unital : Binary.RightUnital Nat.pow := ⟨1, Nat.pow_one, fun e h => by
    have : 2 ^ e = 2 ^ 1 := h 2
    exact Nat.pow_right_injective (Nat.le_refl 2) this⟩

theorem left_unital : ¬ Binary.LeftUnital Nat.pow :=
  fun ⟨e, h, _⟩ => absurd (h 0) (by simp [Nat.pow_zero])

theorem weakly_inversible : ¬ Binary.WeaklyInversible Nat.pow := fun ⟨e, h, i⟩ => by
  rcases h with h | h
  · exact absurd (h 0) (by simp)
  · obtain rfl : e = 1 := by have : 1 ^ e = 1 := h 1; exact Nat.pow_right_injective (Nat.le_refl 2) (h 2)
    obtain ⟨b, h1, h2⟩ := i 2
    have b0 : b = 0 := (Nat.pow_eq_one.mp h1).resolve_left (by decide)
    subst b0; exact absurd h2 (by decide)

theorem regular : ¬ Binary.Regular Nat.pow :=
  fun h => by obtain ⟨x, hx⟩ := h 0; exact absurd hx (by simp)

theorem left_absorbant : Binary.LeftAbsorbant Nat.pow := ⟨1, Nat.one_pow⟩

theorem right_absorbant : ¬ Binary.RightAbsorbant Nat.pow := fun ⟨z, h⟩ => by
  have h1 : 1 ^ z = z := h 1
  rw [Nat.one_pow] at h1; subst h1; exact absurd (h 2) (by decide)

theorem left_divisible : ¬ Binary.LeftDivisible Nat.pow :=
  fun h => by obtain ⟨x, hx, _⟩ := h 0 0; exact absurd hx (by simp)

theorem right_divisible : ¬ Binary.RightDivisible Nat.pow :=
  fun h => by obtain ⟨x, hx, _⟩ := h 1 0; exact absurd hx (by simp)

theorem radicable : ¬ Binary.Radicable Nat.pow :=
  Radicable.not_square (a := 2) fun x h => by
    have h : x ^ x = 2 := h
    rcases Nat.lt_or_ge x 2 with l | l
    · interval_cases x <;> simp at h
    · have := Nat.pow_le_pow_left l x
      have := Nat.pow_le_pow_right (n := 2) (by decide) l
      omega

private theorem times {f g : ℕ → ℕ} (b : ∀ a, g (f a) = a) (k : ∀ a, f (g a) = a) (h : ∀ a b, f (a ^ b) = f a ^ f b) (n : ℕ) : f n = n := by
  -- a number x that becomes 2
  have two : 1 < f (g 2) := by rw [k]; decide
  have mul (m n : ℕ) : f (m * n) = f m * f n := by
    have := h (g 2) (m * n)
    rw [pow_mul, h, h, ← pow_mul] at this
    exact (Nat.pow_right_injective two this).symm
  have pow (m n : ℕ) : f (m ^ n) = f m ^ n := by
    induction n with
    | zero =>
      have := mul 1 1; rw [Nat.mul_one] at this
      have p : f 1 ≠ 0 := fun z => by
        have := mul 1 (g 2); rw [Nat.one_mul, z, Nat.zero_mul, k] at this; exact absurd this (by decide)
      rw [Nat.pow_zero, Nat.pow_zero]; exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero p) (by omega)
    | succ n ih => rw [Nat.pow_succ, mul, ih, Nat.pow_succ]
  have := h (g 2) n
  rw [pow] at this
  exact (Nat.pow_right_injective two this).symm

theorem rigid : Binary.Rigid Nat.pow :=
  fun _ _ b k h => times b k h

end binary.nat.pow
