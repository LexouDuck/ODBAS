import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.NNRat.Defs
import Mathlib.Data.Nat.Cast.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Odbas.Part
import Odbas.Radicable
import Odbas.Repeats
import Odbas.Symmetries
import Proofs.binary.nat.add

/-! (ℚ⁺, +) -/

namespace binary.rat_nonneg.add
open Odbas

private theorem part : Part.Of ((· + ·) : ℚ≥0 → ℚ≥0 → ℚ≥0) Nat.add
    Nat.cast where
  injective h := Nat.cast_injective h
  same a b := (Nat.cast_add a b).symm
private theorem left_zero_of {a b : ℚ≥0} (h : a + b = 0) : a = 0 := (add_eq_zero.mp h).1

theorem closed : Binary.Closed ((· + ·) : ℚ≥0 → ℚ≥0 → ℚ≥0) := fun _ _ => ⟨_, rfl⟩

theorem well_defined : Binary.WellDefined ((· + ·) : ℚ≥0 → ℚ≥0 → ℚ≥0) := by
  rintro a b c d rfl rfl; rfl

theorem associative : Binary.Associative ((· + ·) : ℚ≥0 → ℚ≥0 → ℚ≥0) := add_assoc

theorem commutative : Binary.Commutative ((· + ·) : ℚ≥0 → ℚ≥0 → ℚ≥0) := add_comm

theorem unital : Binary.Unital ((· + ·) : ℚ≥0 → ℚ≥0 → ℚ≥0) :=
  ⟨0, fun a => ⟨add_zero a, zero_add a⟩, fun e h =>
  (add_zero e).symm.trans (h 0).2⟩

theorem left_cancellative : Binary.LeftCancellative ((· + ·) : ℚ≥0 → ℚ≥0 → ℚ≥0) :=
  fun _ _ _ => add_left_cancel

theorem left_inversible : ¬ Binary.LeftInversible ((· + ·) : ℚ≥0 → ℚ≥0 → ℚ≥0) :=
  fun ⟨e, n, h⟩ => by
  obtain rfl : e = 0 := (add_zero e).symm.trans (n 0).2
  obtain ⟨b, h⟩ := h 1
  exact one_ne_zero (left_zero_of ((add_comm 1 b).trans h))

theorem left_absorbant : ¬ Binary.LeftAbsorbant ((· + ·) : ℚ≥0 → ℚ≥0 → ℚ≥0) :=
  fun ⟨z, h⟩ => one_ne_zero (add_eq_left.mp (h 1))

theorem regular : ¬ Binary.Regular ((· + ·) : ℚ≥0 → ℚ≥0 → ℚ≥0) := fun h => by
  obtain ⟨x, h⟩ := h 1
  have : (1 + x : ℚ≥0) = 0 := add_eq_right.mp h
  exact one_ne_zero (left_zero_of this)

theorem left_divisible : ¬ Binary.LeftDivisible ((· + ·) : ℚ≥0 → ℚ≥0 → ℚ≥0) := fun h => by
  obtain ⟨x, h, _⟩ := h 1 0
  exact one_ne_zero (left_zero_of ((add_comm 1 x).trans h))

theorem idempotent : ¬ Binary.Idempotent ((· + ·) : ℚ≥0 → ℚ≥0 → ℚ≥0) :=
  Part.idempotent part binary.nat.add.idempotent

theorem unipotent : ¬ Binary.Unipotent ((· + ·) : ℚ≥0 → ℚ≥0 → ℚ≥0) :=
  Part.unipotent part binary.nat.add.unipotent

theorem left_zeropotent : ¬ Binary.LeftZeropotent ((· + ·) : ℚ≥0 → ℚ≥0 → ℚ≥0) :=
  Part.leftZeropotent part binary.nat.add.left_zeropotent

theorem left_unar : ¬ Binary.LeftUnar ((· + ·) : ℚ≥0 → ℚ≥0 → ℚ≥0) :=
  Part.leftUnar part binary.nat.add.left_unar

theorem left_autodistributive : ¬ Binary.LeftAutodistributive ((· + ·) : ℚ≥0 → ℚ≥0 → ℚ≥0) :=
  Part.leftAutodistributive part binary.nat.add.left_autodistributive

theorem left_zero : ¬ Binary.LeftZero ((· + ·) : ℚ≥0 → ℚ≥0 → ℚ≥0) :=
  Part.leftZero part binary.nat.add.left_zero

theorem right_zero : ¬ Binary.RightZero ((· + ·) : ℚ≥0 → ℚ≥0 → ℚ≥0) :=
  Part.rightZero part binary.nat.add.right_zero

theorem conservative : ¬ Binary.Conservative ((· + ·) : ℚ≥0 → ℚ≥0 → ℚ≥0) :=
  Part.conservative part binary.nat.add.conservative

theorem central : ¬ Binary.Central ((· + ·) : ℚ≥0 → ℚ≥0 → ℚ≥0) :=
  Part.central part binary.nat.add.central

theorem torsion_free : Binary.TorsionFree ((· + ·) : ℚ≥0 → ℚ≥0 → ℚ≥0) :=
  Repeats.conical (e := 0) (fun a => ⟨add_zero a, zero_add a⟩) fun _ _ h => (add_eq_zero.mp h).2

theorem radicable : Binary.Radicable ((· + ·) : ℚ≥0 → ℚ≥0 → ℚ≥0) :=
  Radicable.semifield

theorem rigid : ¬ Binary.Rigid ((· + ·) : ℚ≥0 → ℚ≥0 → ℚ≥0) :=
  Symmetries.not_rigid_pair (2 * ·) (· / 2) (fun a => mul_div_cancel_left₀ a two_ne_zero) (fun a => mul_div_cancel₀ a two_ne_zero)
  (fun a b => by ring) (a := 1) (by norm_num)

end binary.rat_nonneg.add
