import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Odbas.LeftRegular
import Odbas.NearMisses
import Odbas.OpenInterval
import Odbas.Radicable
import Odbas.RealSymmetries
import Odbas.Symmetries

/-! (]-1;1[, ×) -/

namespace binary.interval_11_open.mul
open Odbas Odbas.OpenInterval

theorem well_defined : Binary.WellDefined Odbas.OpenInterval.mul := by rintro a b c d rfl rfl; rfl

theorem closed : Binary.Closed Odbas.OpenInterval.mul := fun _ _ => ⟨_, rfl⟩

theorem associative : Binary.Associative Odbas.OpenInterval.mul := mul_associative

theorem commutative : Binary.Commutative Odbas.OpenInterval.mul := mul_commutative

theorem absorbant : Binary.Absorbant Odbas.OpenInterval.mul :=
  ⟨zero, fun a => ⟨mul_zero' a, zero_mul' a⟩⟩

theorem left_unital : ¬ Binary.LeftUnital Odbas.OpenInterval.mul :=
  fun ⟨e, h, _⟩ => half_never e (h half)

theorem weakly_inversible : ¬ Binary.WeaklyInversible Odbas.OpenInterval.mul := fun ⟨e, h, _⟩ =>
  h.elim (fun h => half_never e (h half)) fun h => half_never' e (h half)

theorem regular : ¬ Binary.Regular Odbas.OpenInterval.mul := fun h => by
  obtain ⟨x, h⟩ := h half; exact half_never _ h

theorem left_cancellative : ¬ Binary.LeftCancellative Odbas.OpenInterval.mul :=
  fun h => half_ne.symm (h zero zero half ((zero_mul' _).trans (zero_mul' _).symm))

theorem left_cancellative_except :
    Binary.Except.LeftCancellative Odbas.OpenInterval.mul ⟨0, by norm_num⟩ :=
  fun _ _ _ h _ _ => mul_cancel h

theorem idempotent : ¬ Binary.Idempotent Odbas.OpenInterval.mul :=
  fun h => half_never half (h half)

theorem conservative : ¬ Binary.Conservative Odbas.OpenInterval.mul :=
  fun h => half_never half ((h half half).elim id id)

theorem unipotent : ¬ Binary.Unipotent Odbas.OpenInterval.mul := fun h => by
  have := value (h half zero); norm_num [mul, half, zero] at this

theorem left_zeropotent : ¬ Binary.LeftZeropotent Odbas.OpenInterval.mul := fun h => by
  have := value (h half half); norm_num [mul, half] at this

theorem left_unar : ¬ Binary.LeftUnar Odbas.OpenInterval.mul := fun h => by
  have := value (h half half zero); norm_num [mul, half, zero] at this

theorem left_zero : ¬ Binary.LeftZero Odbas.OpenInterval.mul :=
  fun h => half_never half (h half half)

theorem right_zero : ¬ Binary.RightZero Odbas.OpenInterval.mul :=
  fun h => half_never half (h half half)

theorem left_autodistributive : ¬ Binary.LeftAutodistributive Odbas.OpenInterval.mul :=
  fun h => by
  have := value (h half half half); norm_num [mul, half] at this

theorem central : ¬ Binary.Central Odbas.OpenInterval.mul := fun h => by
  have := value (h half half half); norm_num [mul, half] at this

theorem left_divisible : ¬ Binary.LeftDivisible Odbas.OpenInterval.mul := fun h => by
  obtain ⟨x, h, _⟩ := h half half; exact half_never x h

theorem unital : ¬ Binary.Unital Odbas.OpenInterval.mul := fun ⟨e, h, _⟩ => no_neutral e h

theorem inversible : ¬ Binary.Inversible Odbas.OpenInterval.mul := fun ⟨e, h, _⟩ => no_neutral e h

theorem left_inversible : ¬ Binary.LeftInversible Odbas.OpenInterval.mul :=
  fun ⟨e, h, _⟩ => no_neutral e h

theorem right_inversible : ¬ Binary.RightInversible Odbas.OpenInterval.mul :=
  fun ⟨e, h, _⟩ => no_neutral e h

theorem centerless : ¬ Binary.Centerless Odbas.OpenInterval.mul := fun ⟨e, h, _⟩ => no_neutral e h

theorem anticommutative : ¬ Binary.Anticommutative Odbas.OpenInterval.mul :=
  fun ⟨e, h, _⟩ => no_neutral e h

theorem left_anticommutative : ¬ Binary.LeftAnticommutative Odbas.OpenInterval.mul :=
  fun ⟨e, h, _⟩ => no_neutral e h

theorem right_anticommutative : ¬ Binary.RightAnticommutative Odbas.OpenInterval.mul :=
  fun ⟨e, h, _⟩ => no_neutral e h

theorem periodic : ¬ Binary.Periodic Odbas.OpenInterval.mul := fun ⟨e, h, _⟩ => no_neutral e h

theorem right_cancellative_except :
    Binary.Except.RightCancellative Odbas.OpenInterval.mul ⟨0, by norm_num⟩ :=
  fun a b c h _ _ k => mul_cancel h <|
  (mul_commutative a b).trans (k.trans (mul_commutative c a))

theorem left_regular : ¬ Binary.LeftRegular Odbas.OpenInterval.mul :=
  fun h => by
  have h := congrArg Subtype.val (h ⟨1 / 2, by norm_num⟩ ⟨1 / 2, by norm_num⟩)
  norm_num [OpenInterval.mul] at h

theorem radicable : ¬ Binary.Radicable Odbas.OpenInterval.mul :=
  Radicable.not_square (a := ⟨-1 / 2, by norm_num⟩) fun x h => by
    have h : x.1 * x.1 = -1 / 2 := congrArg Subtype.val h
    nlinarith [mul_self_nonneg x.1]

theorem rigid : ¬ Binary.Rigid Odbas.OpenInterval.mul :=
  Symmetries.open_mul

end binary.interval_11_open.mul
