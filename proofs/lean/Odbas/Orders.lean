import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Algebra.Order.Positive.Field
import Mathlib.Tactic.NormNum
import Odbas.OperationOrder
import Odbas.PairOrder

/-! Proofs for every total order, ordered group and ordered field, for the files in `Proofs/`. -/

namespace Odbas.Orders
set_option linter.unusedSectionVars false

section Order
open Endorelation
variable {L : Type*} [LinearOrder L]

theorem le_reflexive : Reflexive ((· ≤ ·) : L → L → Prop) := le_refl
theorem le_antiSymmetric : AntiSymmetric ((· ≤ ·) : L → L → Prop) := fun _ _ => le_antisymm
theorem le_transitive : Transitive ((· ≤ ·) : L → L → Prop) := fun _ _ _ => le_trans
theorem le_comparable : Comparable ((· ≤ ·) : L → L → Prop) := le_total

variable [Nonempty L]
theorem le_not_symmetric [NoMaxOrder L] : ¬ Endorelation.Symmetric ((· ≤ ·) : L → L → Prop) := fun h =>
  have ⟨a⟩ := ‹Nonempty L›
  have ⟨b, l⟩ := exists_gt a
  l.not_ge (h a b l.le)
theorem le_not_hasLeast [NoMinOrder L] : ¬ HasLeast ((· ≤ ·) : L → L → Prop) := fun ⟨m, h⟩ =>
  have ⟨a, l⟩ := exists_lt m
  l.not_ge (h a)
theorem le_not_hasGreatest [NoMaxOrder L] : ¬ HasGreatest ((· ≤ ·) : L → L → Prop) := fun ⟨m, h⟩ =>
  have ⟨a, l⟩ := exists_gt m
  l.not_ge (h a)
theorem le_not_hasIncreasingPair [NoMinOrder L] [Nonempty L] :
    ¬ HasIncreasingPair ((· ≤ ·) : L → L → Prop) := fun h => by
  obtain ⟨f, hf⟩ := Nat.exists_strictAnti L
  obtain ⟨i, j, l, r⟩ := h f
  exact absurd (hf l) (not_lt.mpr r)
theorem le_not_subsetsHaveLeast [NoMinOrder L] : ¬ SubsetsHaveLeast ((· ≤ ·) : L → L → Prop) :=
  fun h =>
    have ⟨m, _, l⟩ := h (fun _ => True) ⟨Classical.arbitrary L, trivial⟩
    le_not_hasLeast ⟨m, fun a => l a trivial⟩

end Order

section Operation
open OperationOrder

theorem add_leftCompatible {G : Type*} [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G] :
    LeftCompatible ((· + ·) : G → G → G) (· ≤ ·) := fun _ _ _ => add_le_add le_rfl
theorem mul_leftCompatible {G : Type*} [CommGroup G] [LinearOrder G] [IsOrderedMonoid G] :
    LeftCompatible ((· * ·) : G → G → G) (· ≤ ·) := fun _ _ _ => mul_le_mul' le_rfl

theorem power_add {M : Type*} [AddMonoid M] (a : M) (n : ℕ) :
    Binary.power (· + ·) a n = (n + 1) • a := by
  induction n with
  | zero => exact (one_nsmul a).symm
  | succ n h => rw [succ_nsmul, ← h]
theorem power_mul {M : Type*} [Monoid M] (a : M) (n : ℕ) :
    Binary.power (· * ·) a n = a ^ (n + 1) := by
  induction n with
  | zero => exact (pow_one a).symm
  | succ n h => rw [pow_succ, ← h]

theorem add_archimedean {G : Type*} [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G]
    [_root_.Archimedean G] : OperationOrder.Archimedean ((· + ·) : G → G → G) (· ≤ ·) := by
  refine ⟨0, fun a => ⟨add_zero a, zero_add a⟩, fun a b p n => ?_⟩
  have ⟨k, h⟩ := _root_.Archimedean.arch b (lt_of_le_of_ne p n)
  refine ⟨k, ?_⟩
  rw [power_add, succ_nsmul]
  exact h.trans (le_add_of_nonneg_right p)

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
theorem add_not_positivelyOrdered : ¬ PositivelyOrdered ((· + ·) : K → K → K) (· ≤ ·) :=
  fun h => absurd (h 0 (-1)).1 (by norm_num)
theorem mul_not_leftCompatible : ¬ LeftCompatible ((· * ·) : K → K → K) (· ≤ ·) :=
  fun h => absurd (h 0 1 (-1) zero_le_one) (by norm_num)
theorem mul_not_positivelyOrdered : ¬ PositivelyOrdered ((· * ·) : K → K → K) (· ≤ ·) :=
  fun h => absurd (h 1 0).1 (by norm_num)
theorem mul_archimedean {R : Type*} [Ring R] [LinearOrder R] [IsStrictOrderedRing R]
    [_root_.Archimedean R] : OperationOrder.Archimedean ((· * ·) : R → R → R) (· ≤ ·) := by
  refine ⟨1, fun a => ⟨mul_one a, one_mul a⟩, fun a b p n => ?_⟩
  have ⟨k, h⟩ := pow_unbounded_of_one_lt b (lt_of_le_of_ne p n)
  refine ⟨k, ?_⟩
  rw [power_mul]
  exact h.le.trans (pow_le_pow_right₀ p k.le_succ)

/-! The same for the numbers above 0, which are a group for the multiplication. -/
instance : NoMinOrder {x : K // 0 < x} :=
  ⟨fun ⟨x, h⟩ => ⟨⟨x / 2, half_pos h⟩, half_lt_self h⟩⟩
instance : NoMaxOrder {x : K // 0 < x} :=
  ⟨fun ⟨x, h⟩ => ⟨⟨x + 1, add_pos h one_pos⟩, lt_add_one x⟩⟩
theorem positive_not_positivelyOrdered :
    ¬ PositivelyOrdered ((· * ·) : {x : K // 0 < x} → _ → _) (· ≤ ·) := fun h => by
  have : (1 : K) ≤ 1 * (1 / 2) := (h ⟨1, one_pos⟩ ⟨1 / 2, by norm_num⟩).1
  norm_num at this
theorem positive_archimedean [_root_.Archimedean K] :
    OperationOrder.Archimedean ((· * ·) : {x : K // 0 < x} → _ → _) (· ≤ ·) := by
  refine ⟨1, fun a => ⟨mul_one a, one_mul a⟩, fun a b p n => ?_⟩
  have ⟨k, h⟩ := pow_unbounded_of_one_lt b.1 (show 1 < a.1 from lt_of_le_of_ne p fun h => n (Subtype.ext h))
  refine ⟨k, ?_⟩
  rw [power_mul]
  exact h.le.trans (pow_le_pow_right₀ (show 1 ≤ a.1 from p) k.le_succ)

theorem nonNegativeProducts :
    PairOrder.NonNegativeProducts ((· + ·) : K → K → K) (· * ·) (· ≤ ·) :=
  ⟨0, fun a => ⟨add_zero a, zero_add a⟩, fun _ _ => mul_nonneg⟩

end Operation

end Odbas.Orders
