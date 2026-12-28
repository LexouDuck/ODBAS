import Odbas

/-! (ℕ, max, ≤) -/

namespace operation_order.nat.max_le
open Odbas Odbas.OperationOrder

theorem left_compatible : LeftCompatible Nat.max ((· ≤ ·) : Nat → Nat → Prop) := by intros; grind
theorem right_compatible : RightCompatible Nat.max ((· ≤ ·) : Nat → Nat → Prop) :=
  by intros; grind
theorem positively_ordered : PositivelyOrdered Nat.max ((· ≤ ·) : Nat → Nat → Prop) :=
  by intros; grind

/-- The powers of 1 are all 1, so none exceeds 2. -/
theorem archimedean : ¬ Archimedean Nat.max ((· ≤ ·) : Nat → Nat → Prop) := by
  intro ⟨e, n, h⟩
  have e0 : e = 0 := Nat.le_zero.mp ((n 0).2 ▸ Nat.le_max_left e 0)
  have one k : Binary.power Nat.max 1 k = 1 := by
    induction k with
    | zero => rfl
    | succ k ih => show Nat.max (Binary.power Nat.max 1 k) 1 = 1; rw [ih]; rfl
  have ⟨k, hk⟩ := h 1 2 (e0 ▸ Nat.zero_le 1) (e0 ▸ by decide)
  rw [one] at hk
  exact absurd hk (by decide)

end operation_order.nat.max_le
