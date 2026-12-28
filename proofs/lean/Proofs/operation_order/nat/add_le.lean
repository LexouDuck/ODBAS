import Odbas

/-! (ℕ, +, ≤) -/

namespace operation_order.nat.add_le
open Odbas Odbas.OperationOrder

theorem left_compatible : LeftCompatible Nat.add ((· ≤ ·) : Nat → Nat → Prop) := by intros; grind
theorem right_compatible : RightCompatible Nat.add ((· ≤ ·) : Nat → Nat → Prop) :=
  by intros; grind
theorem positively_ordered : PositivelyOrdered Nat.add ((· ≤ ·) : Nat → Nat → Prop) :=
  by intros; grind

private theorem power_eq (a n : Nat) : Binary.power Nat.add a n = (n + 1) * a := by
  induction n with
  | zero => exact (Nat.one_mul a).symm
  | succ n h => show Binary.power Nat.add a n + a = _; rw [h, Nat.succ_mul (n + 1)]
theorem archimedean : Archimedean Nat.add ((· ≤ ·) : Nat → Nat → Prop) :=
  ⟨0, fun a => ⟨Nat.add_zero a, Nat.zero_add a⟩, fun a b _ n => ⟨b, by
    show b ≤ Binary.power Nat.add a b
    rw [power_eq]
    exact Nat.le_trans b.le_succ (Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero n.symm))⟩⟩

end operation_order.nat.add_le
