import Mathlib.Basic.NNReal.Basic
import Mathlib.Data.Nat.Cast.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Odbas.Part
import Odbas.Radicable
import Odbas.Repeats
import Odbas.Symmetries
import Proofs.binary.nat.add

/-! (ℝ⁺, +) -/

namespace binary.real_nonneg.add
open Odbas

private theorem part : Part.Of ((· + ·) : NNReal → NNReal → NNReal) Nat.add
    Nat.cast where
  injective h := Nat.cast_injective h
  same a b := (Nat.cast_add a b).symm
private theorem left_zero_of {a b : NNReal} (h : a + b = 0) : a = 0 := (add_eq_zero.mp h).1

theorem closed : Binary.Closed ((· + ·) : NNReal → NNReal → NNReal) := fun _ _ => ⟨_, rfl⟩

theorem well_defined : Binary.WellDefined ((· + ·) : NNReal → NNReal → NNReal) := by
  rintro a b c d rfl rfl; rfl

theorem associative : Binary.Associative ((· + ·) : NNReal → NNReal → NNReal) := add_assoc

theorem commutative : Binary.Commutative ((· + ·) : NNReal → NNReal → NNReal) := add_comm

theorem unital : Binary.Unital ((· + ·) : NNReal → NNReal → NNReal) :=
  ⟨0, fun a => ⟨add_zero a, zero_add a⟩, fun e h =>
  (add_zero e).symm.trans (h 0).2⟩

theorem left_cancellative : Binary.LeftCancellative ((· + ·) : NNReal → NNReal → NNReal) :=
  fun _ _ _ => add_left_cancel

theorem left_inversible : ¬ Binary.LeftInversible ((· + ·) : NNReal → NNReal → NNReal) :=
  fun ⟨e, n, h⟩ => by
  obtain rfl : e = 0 := (add_zero e).symm.trans (n 0).2
  obtain ⟨b, h⟩ := h 1
  exact one_ne_zero (left_zero_of ((add_comm 1 b).trans h))

theorem left_absorbant : ¬ Binary.LeftAbsorbant ((· + ·) : NNReal → NNReal → NNReal) :=
  fun ⟨z, h⟩ => one_ne_zero (add_eq_left.mp (h 1))

theorem regular : ¬ Binary.Regular ((· + ·) : NNReal → NNReal → NNReal) := fun h => by
  obtain ⟨x, h⟩ := h 1
  have : (1 + x : NNReal) = 0 := add_eq_right.mp h
  exact one_ne_zero (left_zero_of this)

theorem left_divisible : ¬ Binary.LeftDivisible ((· + ·) : NNReal → NNReal → NNReal) :=
  fun h => by
  obtain ⟨x, h, _⟩ := h 1 0
  exact one_ne_zero (left_zero_of ((add_comm 1 x).trans h))

theorem idempotent : ¬ Binary.Idempotent ((· + ·) : NNReal → NNReal → NNReal) :=
  Part.idempotent part binary.nat.add.idempotent

theorem unipotent : ¬ Binary.Unipotent ((· + ·) : NNReal → NNReal → NNReal) :=
  Part.unipotent part binary.nat.add.unipotent

theorem left_zeropotent : ¬ Binary.LeftZeropotent ((· + ·) : NNReal → NNReal → NNReal) :=
  Part.leftZeropotent part binary.nat.add.left_zeropotent

theorem left_unar : ¬ Binary.LeftUnar ((· + ·) : NNReal → NNReal → NNReal) :=
  Part.leftUnar part binary.nat.add.left_unar

theorem left_autodistributive :
    ¬ Binary.LeftAutodistributive ((· + ·) : NNReal → NNReal → NNReal) :=
  Part.leftAutodistributive part binary.nat.add.left_autodistributive

theorem left_zero : ¬ Binary.LeftZero ((· + ·) : NNReal → NNReal → NNReal) :=
  Part.leftZero part binary.nat.add.left_zero

theorem right_zero : ¬ Binary.RightZero ((· + ·) : NNReal → NNReal → NNReal) :=
  Part.rightZero part binary.nat.add.right_zero

theorem conservative : ¬ Binary.Conservative ((· + ·) : NNReal → NNReal → NNReal) :=
  Part.conservative part binary.nat.add.conservative

theorem central : ¬ Binary.Central ((· + ·) : NNReal → NNReal → NNReal) :=
  Part.central part binary.nat.add.central

theorem torsion_free : Binary.TorsionFree ((· + ·) : NNReal → NNReal → NNReal) :=
  Repeats.conical (e := 0) (fun a => ⟨add_zero a, zero_add a⟩) fun _ _ h => (add_eq_zero.mp h).2

theorem radicable : Binary.Radicable ((· + ·) : NNReal → NNReal → NNReal) :=
  Radicable.semifield

theorem rigid : ¬ Binary.Rigid ((· + ·) : NNReal → NNReal → NNReal) :=
  Symmetries.not_rigid_pair (2 * ·) (· / 2) (fun a => mul_div_cancel_left₀ a two_ne_zero) (fun a => mul_div_cancel₀ a two_ne_zero)
  (fun a b => by ring) (a := 1) (by norm_num)

end binary.real_nonneg.add
