import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.NNRat.Defs
import Mathlib.Data.Nat.Cast.Field
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Odbas.ExceptZero
import Odbas.Part
import Odbas.Radicable
import Odbas.Symmetries
import Odbas.Torsion
import Proofs.binary.nat.mul

/-! (ℚ⁺, ×) -/

namespace binary.rat_nonneg.mul
open Odbas

private theorem part : Part.Of ((· * ·) : ℚ≥0 → ℚ≥0 → ℚ≥0) Nat.mul
    Nat.cast where
  injective h := Nat.cast_injective h
  same a b := (Nat.cast_mul a b).symm

theorem closed : Binary.Closed ((· * ·) : ℚ≥0 → ℚ≥0 → ℚ≥0) := fun _ _ => ⟨_, rfl⟩

theorem well_defined : Binary.WellDefined ((· * ·) : ℚ≥0 → ℚ≥0 → ℚ≥0) := by
  rintro a b c d rfl rfl; rfl

theorem associative : Binary.Associative ((· * ·) : ℚ≥0 → ℚ≥0 → ℚ≥0) := mul_assoc

theorem commutative : Binary.Commutative ((· * ·) : ℚ≥0 → ℚ≥0 → ℚ≥0) := mul_comm

theorem unital : Binary.Unital ((· * ·) : ℚ≥0 → ℚ≥0 → ℚ≥0) :=
  ⟨1, fun a => ⟨mul_one a, one_mul a⟩, fun e h =>
  (mul_one e).symm.trans (h 1).2⟩

theorem left_inversible : ¬ Binary.LeftInversible ((· * ·) : ℚ≥0 → ℚ≥0 → ℚ≥0) :=
  fun ⟨e, n, h⟩ => by
  obtain ⟨b, h⟩ := h 0
  have e0 : e = 0 := h.symm.trans (mul_zero b)
  subst e0; simpa using (n 1).1

theorem left_inversible_except : Binary.Except.LeftInversible ((· * ·) : ℚ≥0 → ℚ≥0 → ℚ≥0) 0 :=
  ExceptZero.mul_leftInversible (fun _ => inv_mul_cancel₀)

theorem absorbant : Binary.Absorbant ((· * ·) : ℚ≥0 → ℚ≥0 → ℚ≥0) :=
  ⟨0, fun a => ⟨mul_zero a, zero_mul a⟩⟩

theorem regular : Binary.Regular ((· * ·) : ℚ≥0 → ℚ≥0 → ℚ≥0) := fun a => by
  rcases eq_or_ne a 0 with rfl | h
  · exact ⟨0, by simp⟩
  · exact ⟨a⁻¹, by simp [h]⟩

theorem left_divisible : ¬ Binary.LeftDivisible ((· * ·) : ℚ≥0 → ℚ≥0 → ℚ≥0) := fun h => by
  obtain ⟨x, h, _⟩ := h 0 1
  exact zero_ne_one ((mul_zero x).symm.trans h)

theorem left_divisible_except : Binary.Except.LeftDivisible ((· * ·) : ℚ≥0 → ℚ≥0 → ℚ≥0) 0 :=
  ExceptZero.mul_leftDivisible ExceptZero.ofField

theorem left_cancellative : ¬ Binary.LeftCancellative ((· * ·) : ℚ≥0 → ℚ≥0 → ℚ≥0) :=
  Part.leftCancellative part binary.nat.mul.left_cancellative

theorem left_cancellative_except : Binary.Except.LeftCancellative ((· * ·) : ℚ≥0 → ℚ≥0 → ℚ≥0) 0 :=
  ExceptZero.mul_leftCancellative ExceptZero.ofField

theorem idempotent : ¬ Binary.Idempotent ((· * ·) : ℚ≥0 → ℚ≥0 → ℚ≥0) :=
  Part.idempotent part binary.nat.mul.idempotent

theorem unipotent : ¬ Binary.Unipotent ((· * ·) : ℚ≥0 → ℚ≥0 → ℚ≥0) :=
  Part.unipotent part binary.nat.mul.unipotent

theorem left_zeropotent : ¬ Binary.LeftZeropotent ((· * ·) : ℚ≥0 → ℚ≥0 → ℚ≥0) :=
  Part.leftZeropotent part binary.nat.mul.left_zeropotent

theorem left_unar : ¬ Binary.LeftUnar ((· * ·) : ℚ≥0 → ℚ≥0 → ℚ≥0) :=
  Part.leftUnar part binary.nat.mul.left_unar

theorem left_autodistributive : ¬ Binary.LeftAutodistributive ((· * ·) : ℚ≥0 → ℚ≥0 → ℚ≥0) :=
  Part.leftAutodistributive part binary.nat.mul.left_autodistributive

theorem left_zero : ¬ Binary.LeftZero ((· * ·) : ℚ≥0 → ℚ≥0 → ℚ≥0) :=
  Part.leftZero part binary.nat.mul.left_zero

theorem right_zero : ¬ Binary.RightZero ((· * ·) : ℚ≥0 → ℚ≥0 → ℚ≥0) :=
  Part.rightZero part binary.nat.mul.right_zero

theorem conservative : ¬ Binary.Conservative ((· * ·) : ℚ≥0 → ℚ≥0 → ℚ≥0) :=
  Part.conservative part binary.nat.mul.conservative

theorem central : ¬ Binary.Central ((· * ·) : ℚ≥0 → ℚ≥0 → ℚ≥0) :=
  Part.central part binary.nat.mul.central

theorem right_cancellative_except :
    Binary.Except.RightCancellative ((· * ·) : ℚ≥0 → ℚ≥0 → ℚ≥0) 0 :=
  ExceptZero.mul_rightCancellative ExceptZero.ofField

theorem right_divisible_except : Binary.Except.RightDivisible ((· * ·) : ℚ≥0 → ℚ≥0 → ℚ≥0) 0 :=
  ExceptZero.mul_rightDivisible ExceptZero.ofField

theorem inversible_except : Binary.Except.Inversible ((· * ·) : ℚ≥0 → ℚ≥0 → ℚ≥0) 0 :=
  ExceptZero.mul_inversible (fun _ => mul_inv_cancel₀) (fun _ => inv_mul_cancel₀)

theorem right_inversible_except : Binary.Except.RightInversible ((· * ·) : ℚ≥0 → ℚ≥0 → ℚ≥0) 0 :=
  ExceptZero.mul_rightInversible (fun _ => mul_inv_cancel₀)

theorem weakly_inversible_except : Binary.Except.WeaklyInversible ((· * ·) : ℚ≥0 → ℚ≥0 → ℚ≥0) 0 :=
  ExceptZero.mul_weaklyInversible (fun _ => mul_inv_cancel₀) (fun _ => inv_mul_cancel₀)

theorem torsion_free : Binary.TorsionFree ((· * ·) : ℚ≥0 → ℚ≥0 → ℚ≥0) :=
  Torsion.mul (G := ℚ≥0) fun n _ h => (pow_eq_one_iff.mp h).resolve_right n.succ_ne_zero

theorem radicable : ¬ Binary.Radicable ((· * ·) : ℚ≥0 → ℚ≥0 → ℚ≥0) :=
  Radicable.not_square (a := 2) fun x h => Radicable.two_ne x (by exact_mod_cast congrArg NNRat.cast h)

theorem rigid : ¬ Binary.Rigid ((· * ·) : ℚ≥0 → ℚ≥0 → ℚ≥0) :=
  Symmetries.not_rigid (·⁻¹) inv_inv mul_inv (a := 2) fun h => by
    have h := congrArg (· * 2) h; norm_num at h

end binary.rat_nonneg.mul
