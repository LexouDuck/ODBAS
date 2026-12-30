import Odbas

/-! (ℕ, ×, ≤) -/

namespace operation_order.nat.mul_le
open Odbas Odbas.OperationOrder

theorem positively_ordered : ¬ PositivelyOrdered Nat.mul ((· ≤ ·) : Nat → Nat → Prop) :=
  fun h => absurd (h 0 1) (by decide)
theorem left_compatible : LeftCompatible Nat.mul ((· ≤ ·) : Nat → Nat → Prop) :=
  fun _ _ c => Nat.mul_le_mul_left c

theorem positively_ordered_except :
    OperationOrder.Except.PositivelyOrdered Nat.mul ((· ≤ ·) : Nat → Nat → Prop) 0 :=
  fun a b h k =>
  ⟨Nat.le_mul_of_pos_right a (Nat.pos_of_ne_zero k), Nat.le_mul_of_pos_left b (Nat.pos_of_ne_zero h)⟩

private theorem power_eq (a n : Nat) : Binary.power Nat.mul a n = a ^ (n + 1) := by
  induction n with
  | zero => exact (Nat.pow_one a).symm
  | succ n h => show Binary.power Nat.mul a n * a = _; rw [h, Nat.pow_succ a (n + 1)]
theorem archimedean : Archimedean Nat.mul ((· ≤ ·) : Nat → Nat → Prop) :=
  ⟨1, fun a => ⟨Nat.mul_one a, Nat.one_mul a⟩, fun a b p n => ⟨b, by
    show b ≤ Binary.power Nat.mul a b
    rw [power_eq]
    have h : b + 1 < a ^ (b + 1) := Nat.lt_pow_self (Nat.lt_of_le_of_ne p n)
    omega⟩⟩

end operation_order.nat.mul_le
