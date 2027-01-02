import Mathlib.Data.Nat.Bitwise
import Odbas
import Odbas.Towers

/-! (ℕ, ⊕) -/

namespace binary.nat.bit_xor
open Odbas

private theorem changes (z : Nat) : Nat.xor z 1 ≠ z := fun h => by
  have : z ^^^ (z ^^^ 1) = z ^^^ z := congrArg (z ^^^ ·) h
  rw [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at this; exact absurd this (by decide)

theorem well_defined : Binary.WellDefined Nat.xor := by
  rintro a b c d rfl rfl; rfl

theorem closed : Binary.Closed Nat.xor := fun _ _ => ⟨_, rfl⟩

theorem unital : Binary.Unital Nat.xor :=
  ⟨0, fun a => ⟨Nat.xor_zero a, Nat.zero_xor a⟩, fun e h =>
    (Nat.zero_xor e).symm.trans (h 0).1⟩

theorem inversible : Binary.Inversible Nat.xor :=
  ⟨0, fun a => ⟨Nat.xor_zero a, Nat.zero_xor a⟩, fun a =>
    ⟨a, Nat.xor_self a, Nat.xor_self a⟩⟩

theorem associative : Binary.Associative Nat.xor := Nat.xor_assoc

theorem commutative : Binary.Commutative Nat.xor := Nat.xor_comm

theorem absorbant : ¬ Binary.Absorbant Nat.xor := fun ⟨z, h⟩ => changes z (h 1).2

theorem left_absorbant : ¬ Binary.LeftAbsorbant Nat.xor := fun ⟨z, h⟩ => changes z (h 1)

theorem right_absorbant : ¬ Binary.RightAbsorbant Nat.xor :=
  fun ⟨z, h⟩ => changes z ((Nat.xor_comm z 1).trans (h 1))

theorem idempotent : ¬ Binary.Idempotent Nat.xor := fun h => absurd (h 1) (by decide)

theorem conservative : ¬ Binary.Conservative Nat.xor := fun h => absurd (h 1 2) (by decide)

theorem unipotent : Binary.Unipotent Nat.xor :=
  fun a b => (Nat.xor_self a).trans (Nat.xor_self b).symm

theorem periodic : Binary.Periodic Nat.xor :=
  ⟨0, fun a => ⟨Nat.xor_zero a, Nat.zero_xor a⟩, fun a => ⟨1, Nat.xor_self a⟩⟩

theorem left_zeropotent : ¬ Binary.LeftZeropotent Nat.xor := fun h => absurd (h 0 1) (by decide)

theorem right_zeropotent : ¬ Binary.RightZeropotent Nat.xor :=
  fun h => absurd (h 0 1) (by decide)

theorem left_unar : ¬ Binary.LeftUnar Nat.xor := fun h => absurd (h 0 0 1) (by decide)

theorem right_unar : ¬ Binary.RightUnar Nat.xor := fun h => absurd (h 0 0 1) (by decide)

theorem left_autodistributive : ¬ Binary.LeftAutodistributive Nat.xor :=
  fun h => absurd (h 1 0 0) (by decide)

theorem right_autodistributive : ¬ Binary.RightAutodistributive Nat.xor :=
  fun h => absurd (h 1 0 0) (by decide)

theorem central : ¬ Binary.Central Nat.xor := fun h => absurd (h 1 0 0) (by decide)

theorem simple : ¬ Binary.Simple Nat.xor :=
  Towers.not_simple_of (e := 0) (a := 1) (b := 2) (N := (· < 2)) (fun a => ⟨Nat.xor_zero a, Nat.zero_xor a⟩)
  ⟨by decide, fun a b h k => Nat.xor_lt_two_pow (n := 1) h k, fun a b h k => by
    rwa [← Nat.xor_eq_zero_iff.mp h], fun a b n h k => by
    obtain rfl := Nat.xor_eq_zero_iff.mp h
    rwa [show Nat.xor (Nat.xor a n) a = n by rw [show Nat.xor a n = Nat.xor n a from Nat.xor_comm a n]; exact (Nat.xor_assoc n a a).trans ((congrArg (Nat.xor n) (Nat.xor_self a)).trans (Nat.xor_zero n))]⟩ (by decide) (by decide) (by decide)

end binary.nat.bit_xor
