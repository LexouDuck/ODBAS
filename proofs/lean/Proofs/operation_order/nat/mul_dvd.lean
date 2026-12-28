import Odbas

/-! (ℕ, ×, ∣) -/

namespace operation_order.nat.mul_dvd
open Odbas Odbas.OperationOrder
theorem left_compatible : LeftCompatible Nat.mul ((· ∣ ·) : Nat → Nat → Prop) :=
  fun _ _ c => Nat.mul_dvd_mul_left c
theorem positively_ordered : PositivelyOrdered Nat.mul ((· ∣ ·) : Nat → Nat → Prop) :=
  fun a b => ⟨Nat.dvd_mul_right a b, Nat.dvd_mul_left b a⟩
/-- 3 divides no power of 2. -/
theorem archimedean : ¬ Archimedean Nat.mul ((· ∣ ·) : Nat → Nat → Prop) := by
  intro ⟨e, n, h⟩
  have e1 : e = 1 := (Nat.one_mul e).symm.trans (n 1).1
  subst e1
  have ⟨k, hk⟩ := h 2 3 (by decide) (by decide)
  have two k : Binary.power Nat.mul 2 k % 3 ≠ 0 := by
    induction k with
    | zero => decide
    | succ k ih => show Binary.power Nat.mul 2 k * 2 % 3 ≠ 0; omega
  exact two k (Nat.mod_eq_zero_of_dvd hk)

end operation_order.nat.mul_dvd
