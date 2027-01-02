import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Odbas.Generic
import Odbas.Symmetries

/-! (𝔽ₚ, −) -/

namespace binary.fp.sub
open Odbas
variable (p : ℕ) [Fact p.Prime]
set_option linter.unusedSectionVars false

theorem closed : Binary.Closed ((· - ·) : ZMod p → ZMod p → ZMod p) := Generic.sub_closed

theorem left_unital :
    ¬ ∀ (p : ℕ) [Fact p.Prime], Binary.LeftUnital ((· - ·) : ZMod p → ZMod p → ZMod p) :=
  fun h => absurd (h 3) (by decide)

theorem right_unital : Binary.RightUnital ((· - ·) : ZMod p → ZMod p → ZMod p) :=
  Generic.sub_rightUnital

theorem weakly_inversible : Binary.WeaklyInversible ((· - ·) : ZMod p → ZMod p → ZMod p) :=
  Generic.sub_weaklyInversible

theorem associative :
    ¬ ∀ (p : ℕ) [Fact p.Prime], Binary.Associative ((· - ·) : ZMod p → ZMod p → ZMod p) :=
  fun h => absurd (h 3) (by decide)

theorem flexible :
    ¬ ∀ (p : ℕ) [Fact p.Prime], Binary.Flexible ((· - ·) : ZMod p → ZMod p → ZMod p) :=
  fun h => absurd (h 3) (by decide)

theorem commutative :
    ¬ ∀ (p : ℕ) [Fact p.Prime], Binary.Commutative ((· - ·) : ZMod p → ZMod p → ZMod p) :=
  fun h => absurd (h 3) (by decide)

theorem left_absorbant : ¬ Binary.LeftAbsorbant ((· - ·) : ZMod p → ZMod p → ZMod p) :=
  Generic.sub_not_leftAbsorbant one_ne_zero

theorem right_absorbant : ¬ Binary.RightAbsorbant ((· - ·) : ZMod p → ZMod p → ZMod p) :=
  Generic.sub_not_rightAbsorbant one_ne_zero

theorem idempotent : ¬ Binary.Idempotent ((· - ·) : ZMod p → ZMod p → ZMod p) :=
  Generic.sub_not_idempotent one_ne_zero

theorem unipotent : Binary.Unipotent ((· - ·) : ZMod p → ZMod p → ZMod p) :=
  Generic.sub_unipotent

theorem left_zeropotent : ¬ Binary.LeftZeropotent ((· - ·) : ZMod p → ZMod p → ZMod p) :=
  Generic.sub_not_leftZeropotent one_ne_zero

theorem right_zeropotent : ¬ Binary.RightZeropotent ((· - ·) : ZMod p → ZMod p → ZMod p) :=
  Generic.sub_not_rightZeropotent one_ne_zero

theorem well_defined : Binary.WellDefined ((· - ·) : ZMod p → ZMod p → ZMod p) :=
  Generic.sub_wellDefined

theorem left_unar : ¬ Binary.LeftUnar ((· - ·) : ZMod p → ZMod p → ZMod p) :=
  Generic.sub_not_leftUnar one_ne_zero

theorem right_unar : ¬ Binary.RightUnar ((· - ·) : ZMod p → ZMod p → ZMod p) :=
  Generic.sub_not_rightUnar one_ne_zero

theorem left_autodistributive :
    ¬ Binary.LeftAutodistributive ((· - ·) : ZMod p → ZMod p → ZMod p) :=
  Generic.sub_not_leftAutodistributive one_ne_zero

theorem right_autodistributive :
    ¬ Binary.RightAutodistributive ((· - ·) : ZMod p → ZMod p → ZMod p) :=
  Generic.sub_not_rightAutodistributive one_ne_zero

theorem left_alternative :
    ¬ ∀ (p : ℕ) [Fact p.Prime], Binary.LeftAlternative ((· - ·) : ZMod p → ZMod p → ZMod p) :=
  fun h => absurd (h 3) (by decide)

theorem right_alternative :
    ¬ ∀ (p : ℕ) [Fact p.Prime], Binary.RightAlternative ((· - ·) : ZMod p → ZMod p → ZMod p) :=
  fun h => absurd (h 3) (by decide)

theorem medial : Binary.Medial ((· - ·) : ZMod p → ZMod p → ZMod p) := Generic.sub_medial

theorem jordan_identity : Binary.JordanIdentity ((· - ·) : ZMod p → ZMod p → ZMod p) :=
  Generic.sub_jordanIdentity

theorem left_divisible : Binary.LeftDivisible ((· - ·) : ZMod p → ZMod p → ZMod p) :=
  Generic.sub_leftDivisible

theorem right_divisible : Binary.RightDivisible ((· - ·) : ZMod p → ZMod p → ZMod p) :=
  Generic.sub_rightDivisible

theorem uniquely_regular : Binary.UniquelyRegular ((· - ·) : ZMod p → ZMod p → ZMod p) :=
  Generic.sub_uniquelyRegular

theorem power_associative :
    ¬ ∀ (p : ℕ) [Fact p.Prime], Binary.PowerAssociative ((· - ·) : ZMod p → ZMod p → ZMod p) :=
  fun h => absurd (h 3 1 0 1) (by decide)

theorem moufang :
    ¬ ∀ (p : ℕ) [Fact p.Prime], Binary.Moufang ((· - ·) : ZMod p → ZMod p → ZMod p) :=
  fun h => absurd (h 3 1 0 0) (by decide)

theorem left_involutory :
    ∀ (p : ℕ) [Fact p.Prime], Binary.LeftInvolutory ((· - ·) : ZMod p → ZMod p → ZMod p) :=
  fun p _ => fun a b => sub_sub_cancel a b

private instance : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩

theorem rigid : ¬ ∀ (p : ℕ) [Fact p.Prime], Binary.Rigid ((· - ·) : ZMod p → ZMod p → ZMod p) :=
  fun h => Symmetries.not_rigid (-·) (by decide) (by decide) (a := (1 : ZMod 3)) (by decide) (h 3)

end binary.fp.sub
