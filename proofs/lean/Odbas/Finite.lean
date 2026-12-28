import Mathlib.GroupTheory.OrderOfElement
import Odbas.Orders

/-! What is true of every finite group. -/

namespace Odbas.Finite

theorem add_periodic {G : Type*} [AddCommGroup G] [_root_.Finite G] :
    Binary.Periodic ((· + ·) : G → G → G) := by
  refine ⟨0, fun a => ⟨add_zero a, zero_add a⟩, fun a => ?_⟩
  have ⟨n, pos, h⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp (isOfFinAddOrder_of_finite a)
  refine ⟨n - 1, ?_⟩
  rw [Orders.power_add, Nat.sub_add_cancel pos]
  exact h

end Odbas.Finite
