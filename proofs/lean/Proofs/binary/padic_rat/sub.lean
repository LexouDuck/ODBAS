import Mathlib.NumberTheory.Padics.PadicNumbers
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Odbas.Generic
import Odbas.Symmetries

/-! (ℚₚ, −), partly from the first drafts of these proofs -/

namespace binary.padic_rat.sub
open Odbas
variable (p : ℕ) [Fact p.Prime]
set_option linter.unusedSectionVars false

theorem closed : Binary.Closed ((· - ·) : Padic p → Padic p → Padic p) := Generic.sub_closed

theorem left_unital : ¬ Binary.LeftUnital ((· - ·) : Padic p → Padic p → Padic p) :=
  Generic.sub_not_leftUnital (x := 1) (by norm_num)

theorem right_unital : Binary.RightUnital ((· - ·) : Padic p → Padic p → Padic p) :=
  Generic.sub_rightUnital

theorem weakly_inversible : Binary.WeaklyInversible ((· - ·) : Padic p → Padic p → Padic p) :=
  Generic.sub_weaklyInversible

theorem left_cancellative : Binary.LeftCancellative ((· - ·) : Padic p → Padic p → Padic p) := by
  intro a b c h
  -- Convert subtraction to addition of negative
  simp only [sub_eq_add_neg] at h
  -- Cancel a from both sides of a + -b = a + -c
  exact neg_inj.mp (add_left_cancel h)

theorem right_cancellative : Binary.RightCancellative ((· - ·) : Padic p → Padic p → Padic p) :=
  by
  intro a b c h
  -- Convert subtraction to addition of negative
  simp only [sub_eq_add_neg] at h
  -- Cancel -a from both sides of b + -a = c + -a
  exact add_right_cancel h

theorem associative : ¬ Binary.Associative ((· - ·) : Padic p → Padic p → Padic p) :=
  Generic.sub_not_associative (x := 1) (by norm_num)

theorem flexible : ¬ Binary.Flexible ((· - ·) : Padic p → Padic p → Padic p) := by
  intro h
  -- Counterexample with 1 and 2
  have h1 : ((1 : Padic p) - 2) - 1 = 1 - (2 - 1) := h 1 2
  have left_eq : ((1 : Padic p) - 2) - 1 = -2 := by norm_num
  have right_eq : (1 : Padic p) - (2 - 1) = 0 := by norm_num
  rw [left_eq, right_eq] at h1
  -- This is a contradiction since -2 ≠ 0 in ℚₚ
  exact absurd h1 (by norm_num)

theorem commutative : ¬ Binary.Commutative ((· - ·) : Padic p → Padic p → Padic p) :=
  Generic.sub_not_commutative (x := 1) (by norm_num)

theorem left_absorbant : ¬ Binary.LeftAbsorbant ((· - ·) : Padic p → Padic p → Padic p) := by
  intro ⟨z, h⟩
  -- First test case: a = z
  have h_z : z - z = z := h z
  simp only [sub_self] at h_z
  -- Now we know z must be 0. Test with a = 1
  have h_1 : z - 1 = z := h 1
  rw [← h_z] at h_1
  norm_num at h_1  -- This gives the contradiction

theorem right_absorbant : ¬ Binary.RightAbsorbant ((· - ·) : Padic p → Padic p → Padic p) := by
  intro ⟨z, h⟩
  -- First test case: a = z
  have h_z : z - z = z := h z
  simp only [sub_self] at h_z
  -- Now we know z must be 0. Test with a = 1
  have h_1 : 1 - z = z := h 1
  rw [← h_z] at h_1
  norm_num at h_1  -- This gives the contradiction

theorem idempotent : ¬ Binary.Idempotent ((· - ·) : Padic p → Padic p → Padic p) :=
  Generic.sub_not_idempotent one_ne_zero

theorem unipotent : Binary.Unipotent ((· - ·) : Padic p → Padic p → Padic p) :=
  Generic.sub_unipotent

theorem left_zeropotent : ¬ Binary.LeftZeropotent ((· - ·) : Padic p → Padic p → Padic p) :=
  Generic.sub_not_leftZeropotent one_ne_zero

theorem right_zeropotent : ¬ Binary.RightZeropotent ((· - ·) : Padic p → Padic p → Padic p) :=
  Generic.sub_not_rightZeropotent one_ne_zero

theorem well_defined : Binary.WellDefined ((· - ·) : Padic p → Padic p → Padic p) :=
  Generic.sub_wellDefined

theorem left_unar : ¬ Binary.LeftUnar ((· - ·) : Padic p → Padic p → Padic p) :=
  Generic.sub_not_leftUnar one_ne_zero

theorem right_unar : ¬ Binary.RightUnar ((· - ·) : Padic p → Padic p → Padic p) :=
  Generic.sub_not_rightUnar one_ne_zero

theorem left_autodistributive :
    ¬ Binary.LeftAutodistributive ((· - ·) : Padic p → Padic p → Padic p) :=
  Generic.sub_not_leftAutodistributive one_ne_zero

theorem right_autodistributive :
    ¬ Binary.RightAutodistributive ((· - ·) : Padic p → Padic p → Padic p) :=
  Generic.sub_not_rightAutodistributive one_ne_zero

theorem left_alternative : ¬ Binary.LeftAlternative ((· - ·) : Padic p → Padic p → Padic p) := by
  intro h
  have h1 := h 1 2
  -- Simplify (1 - 1) - 2 = 1 - (1 - 2)
  simp only [sub_self, zero_sub] at h1
  norm_num at h1  -- Contradiction: -2 ≠ 2

theorem right_alternative : ¬ Binary.RightAlternative ((· - ·) : Padic p → Padic p → Padic p) :=
  by
  intro h
  have h1 := h 2 1
  -- Simplify (1 - 2) - 2 = 1 - (2 - 2)
  simp only [sub_self, sub_sub] at h1
  norm_num at h1  -- Contradiction: -3 ≠ 1

theorem medial : Binary.Medial ((· - ·) : Padic p → Padic p → Padic p) := by
  intro x y z w
  simp only [sub_eq_add_neg]
  ring

theorem jordan_identity : Binary.JordanIdentity ((· - ·) : Padic p → Padic p → Padic p) :=
  Generic.sub_jordanIdentity

theorem left_divisible : Binary.LeftDivisible ((· - ·) : Padic p → Padic p → Padic p) :=
  Generic.sub_leftDivisible

theorem right_divisible : Binary.RightDivisible ((· - ·) : Padic p → Padic p → Padic p) :=
  Generic.sub_rightDivisible

theorem uniquely_regular : Binary.UniquelyRegular ((· - ·) : Padic p → Padic p → Padic p) :=
  Generic.sub_uniquelyRegular

theorem power_associative : ¬ Binary.PowerAssociative ((· - ·) : Padic p → Padic p → Padic p) :=
  Generic.sub_not_powerAssociative (x := 1) (by norm_num)

theorem moufang : ¬ Binary.Moufang ((· - ·) : Padic p → Padic p → Padic p) :=
  Generic.sub_not_moufang (x := 1) (by norm_num)

theorem left_involutory :
    ∀ (p : ℕ) [Fact p.Prime], Binary.LeftInvolutory ((· - ·) : Padic p → Padic p → Padic p) :=
  fun p _ => fun a b => sub_sub_cancel a b

theorem rigid : ∀ (p : ℕ) [Fact p.Prime], ¬ Binary.Rigid ((· - ·) : Padic p → Padic p → Padic p) :=
  fun p _ => Symmetries.not_rigid (-·) neg_neg (fun a b => by show -(a - b) = -a - -b; rw [neg_sub_neg, neg_sub]) (a := 1) fun h => two_ne_zero (α := ℚ_[p]) (by
    rw [← one_add_one_eq_two]; exact eq_neg_iff_add_eq_zero.mp h.symm)

end binary.padic_rat.sub
