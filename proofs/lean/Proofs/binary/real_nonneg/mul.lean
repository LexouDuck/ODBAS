import Mathlib.Basic.NNReal.Basic
import Mathlib.Data.Nat.Cast.Field
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Odbas.ExceptZero
import Odbas.Part
import Odbas.Radicable
import Odbas.Symmetries
import Odbas.Torsion
import Proofs.binary.nat.mul

/-! (ℝ⁺, ×) -/

namespace binary.real_nonneg.mul
open Odbas

private theorem part : Part.Of ((· * ·) : NNReal → NNReal → NNReal) Nat.mul
    Nat.cast where
  injective h := Nat.cast_injective h
  same a b := (Nat.cast_mul a b).symm

theorem closed : Binary.Closed ((· * ·) : NNReal → NNReal → NNReal) := fun _ _ => ⟨_, rfl⟩

theorem well_defined : Binary.WellDefined ((· * ·) : NNReal → NNReal → NNReal) := by
  rintro a b c d rfl rfl; rfl

theorem associative : Binary.Associative ((· * ·) : NNReal → NNReal → NNReal) := mul_assoc

theorem commutative : Binary.Commutative ((· * ·) : NNReal → NNReal → NNReal) := mul_comm

theorem unital : Binary.Unital ((· * ·) : NNReal → NNReal → NNReal) :=
  ⟨1, fun a => ⟨mul_one a, one_mul a⟩, fun e h =>
  (mul_one e).symm.trans (h 1).2⟩

theorem left_inversible : ¬ Binary.LeftInversible ((· * ·) : NNReal → NNReal → NNReal) :=
  fun ⟨e, n, h⟩ => by
  obtain ⟨b, h⟩ := h 0
  have e0 : e = 0 := h.symm.trans (mul_zero b)
  subst e0; simpa using (n 1).1

theorem left_inversible_except :
    Binary.Except.LeftInversible ((· * ·) : NNReal → NNReal → NNReal) 0 :=
  ExceptZero.mul_leftInversible (fun _ => inv_mul_cancel₀)

theorem absorbant : Binary.Absorbant ((· * ·) : NNReal → NNReal → NNReal) :=
  ⟨0, fun a => ⟨mul_zero a, zero_mul a⟩⟩

theorem regular : Binary.Regular ((· * ·) : NNReal → NNReal → NNReal) := fun a => by
  rcases eq_or_ne a 0 with rfl | h
  · exact ⟨0, by simp⟩
  · exact ⟨a⁻¹, by simp [h]⟩

theorem left_divisible : ¬ Binary.LeftDivisible ((· * ·) : NNReal → NNReal → NNReal) :=
  fun h => by
  obtain ⟨x, h, _⟩ := h 0 1
  exact zero_ne_one ((mul_zero x).symm.trans h)

theorem left_divisible_except :
    Binary.Except.LeftDivisible ((· * ·) : NNReal → NNReal → NNReal) 0 :=
  ExceptZero.mul_leftDivisible ExceptZero.ofField

theorem left_cancellative : ¬ Binary.LeftCancellative ((· * ·) : NNReal → NNReal → NNReal) :=
  Part.leftCancellative part binary.nat.mul.left_cancellative

theorem left_cancellative_except :
    Binary.Except.LeftCancellative ((· * ·) : NNReal → NNReal → NNReal) 0 :=
  ExceptZero.mul_leftCancellative ExceptZero.ofField

theorem idempotent : ¬ Binary.Idempotent ((· * ·) : NNReal → NNReal → NNReal) :=
  Part.idempotent part binary.nat.mul.idempotent

theorem unipotent : ¬ Binary.Unipotent ((· * ·) : NNReal → NNReal → NNReal) :=
  Part.unipotent part binary.nat.mul.unipotent

theorem left_zeropotent : ¬ Binary.LeftZeropotent ((· * ·) : NNReal → NNReal → NNReal) :=
  Part.leftZeropotent part binary.nat.mul.left_zeropotent

theorem left_unar : ¬ Binary.LeftUnar ((· * ·) : NNReal → NNReal → NNReal) :=
  Part.leftUnar part binary.nat.mul.left_unar

theorem left_autodistributive :
    ¬ Binary.LeftAutodistributive ((· * ·) : NNReal → NNReal → NNReal) :=
  Part.leftAutodistributive part binary.nat.mul.left_autodistributive

theorem left_zero : ¬ Binary.LeftZero ((· * ·) : NNReal → NNReal → NNReal) :=
  Part.leftZero part binary.nat.mul.left_zero

theorem right_zero : ¬ Binary.RightZero ((· * ·) : NNReal → NNReal → NNReal) :=
  Part.rightZero part binary.nat.mul.right_zero

theorem conservative : ¬ Binary.Conservative ((· * ·) : NNReal → NNReal → NNReal) :=
  Part.conservative part binary.nat.mul.conservative

theorem central : ¬ Binary.Central ((· * ·) : NNReal → NNReal → NNReal) :=
  Part.central part binary.nat.mul.central

theorem right_cancellative_except :
    Binary.Except.RightCancellative ((· * ·) : NNReal → NNReal → NNReal) 0 :=
  ExceptZero.mul_rightCancellative ExceptZero.ofField

theorem right_divisible_except :
    Binary.Except.RightDivisible ((· * ·) : NNReal → NNReal → NNReal) 0 :=
  ExceptZero.mul_rightDivisible ExceptZero.ofField

theorem inversible_except : Binary.Except.Inversible ((· * ·) : NNReal → NNReal → NNReal) 0 :=
  ExceptZero.mul_inversible (fun _ => mul_inv_cancel₀) (fun _ => inv_mul_cancel₀)

theorem right_inversible_except :
    Binary.Except.RightInversible ((· * ·) : NNReal → NNReal → NNReal) 0 :=
  ExceptZero.mul_rightInversible (fun _ => mul_inv_cancel₀)

theorem weakly_inversible_except :
    Binary.Except.WeaklyInversible ((· * ·) : NNReal → NNReal → NNReal) 0 :=
  ExceptZero.mul_weaklyInversible (fun _ => mul_inv_cancel₀) (fun _ => inv_mul_cancel₀)

theorem torsion_free : Binary.TorsionFree ((· * ·) : NNReal → NNReal → NNReal) :=
  Torsion.mul (G := NNReal) fun n _ h => (pow_eq_one_iff.mp h).resolve_right n.succ_ne_zero

theorem radicable : Binary.Radicable ((· * ·) : NNReal → NNReal → NNReal) :=
  Radicable.mul fun n a => by
    obtain ⟨x, p, e⟩ := Radicable.real_root a.2 n
    exact ⟨⟨x, p⟩, NNReal.eq (by push_cast; exact e)⟩

theorem rigid : ¬ Binary.Rigid ((· * ·) : NNReal → NNReal → NNReal) :=
  Symmetries.not_rigid (·⁻¹) inv_inv mul_inv (a := 2) fun h => by
    have h := congrArg (· * 2) h; norm_num at h

end binary.real_nonneg.mul
