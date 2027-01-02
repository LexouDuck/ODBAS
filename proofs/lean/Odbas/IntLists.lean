import Mathlib.Algebra.Order.Ring.Int
import Odbas.Lists

/-! The greatest common divisor and the least common multiple of any number of integers. They are those of
the absolute values, so they are never negative. -/

namespace Odbas.IntLists
open Nary

/-- An operation on natural numbers, done on the absolute values. -/
def of (N : List ℕ → ℕ) (l : List ℤ) : ℤ := (N (l.map Int.natAbs) : ℕ)

variable {N : List ℕ → ℕ} {f : ℕ → ℕ → ℕ} {e : ℕ}

theorem negative (l : List ℤ) : of N l ≠ -1 := fun h => by
  have := Int.natCast_nonneg (N (l.map Int.natAbs)); rw [of] at h; omega
theorem closed : Closed (of N) := fun _ _ => ⟨_, rfl⟩
theorem wellDefined : WellDefined (of N) := fun _ _ h => by rw [h]
theorem not_unital : ¬ Unital (of N) := fun ⟨_, h, _⟩ => negative _ (h.1 (-1)).1
theorem not_idempotent : ¬ Idempotent (of N) := fun h => negative _ (h (-1) 0)
theorem not_nearUnanimity : ¬ NearUnanimity (of N) := fun h => negative _ (h (-1) 0 2 0 (Nat.le_refl 2))
theorem not_malcev : ¬ Malcev (of N) := fun h => negative _ (h 0 (-1)).1
theorem not_cancellative : ¬ Cancellative (of N) := fun h => absurd (h [] [] 1 (-1) rfl) (by decide)

section
variable (F : Lists.Folds N f e)
include F
theorem associative : Associative (of N) := fun l m k h => by
  have := Lists.associative F (l.map Int.natAbs) (m.map Int.natAbs) (k.map Int.natAbs) (by simpa using h)
  simp only [of, List.map_append, List.map_cons, Int.natAbs_natCast]
  rw [this]
theorem commutative : Commutative (of N) := fun _ _ h =>
  congrArg Nat.cast (Lists.commutative F _ _ (h.map Int.natAbs))
theorem absorbant {z : ℕ} (h : ∀ a, f z a = z) : Absorbant (of N) := ⟨z, fun l m => by
  induction l with
  | nil => cases m
  | cons a l ih =>
    rw [of, List.map_cons, F.cons]
    rcases List.mem_cons.mp m with rfl | m
    · rw [Int.natAbs_natCast, h]
    · rw [Int.natCast_inj.mp (ih m), F.comm, h]⟩
theorem totallySymmetric (i : ∀ a, f a a = a) : TotallySymmetric (of N) := fun l m _ _ h =>
  congrArg Nat.cast (Lists.same F i fun a => by
    simp only [List.mem_map]
    exact exists_congr fun b => and_congr_left fun _ => h b)
theorem barycentricallyAssociative (i : ∀ a, f a a = a) : BarycentricallyAssociative (of N) := fun l m k h => by
  have hm : 0 < m.length := List.length_pos_iff.mpr h
  refine congrArg Nat.cast ?_
  simp only [List.map_append, List.map_replicate, Int.natAbs_natCast, of]
  rw [Lists.append F, Lists.append F, Lists.append F, Lists.append F]
  have := Lists.idempotent F i (N (m.map Int.natAbs)) (m.length - 1)
  rw [Nat.sub_add_cancel hm] at this
  rw [this]
end

end Odbas.IntLists
