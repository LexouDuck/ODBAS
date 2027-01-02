import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.GroupWithZero.Action
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.Module.Defs
import Mathlib.Data.Int.Cast.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring
import Odbas.Nary

/-! The alternating sum: the first number minus the second, plus the third, minus the fourth… -/

namespace Odbas.Alternating
open Nary
variable {A : Type u} [AddCommGroup A]

/-- `a₀ − a₁ + a₂ − a₃ + …`, and 0 for an empty list. -/
def sum : List A → A
  | [] => 0
  | a :: l => a - sum l

/-- What is added after `n` numbers is counted with the sign of the place where it is. -/
def sign (n : ℕ) : ℤ := (-1) ^ n

theorem append (l m : List A) : sum (l ++ m) = sum l + sign l.length • sum m := by
  induction l with
  | nil => simp [sum, sign]
  | cons a l ih => rw [List.cons_append, sum, sum, ih, List.length_cons, show sign (l.length + 1) = -sign l.length by rw [sign, sign, pow_succ, mul_neg_one], neg_smul]; abel
private theorem sign_cancel {n : ℕ} {a b : A} (h : sign n • a = sign n • b) : a = b := by
  rcases neg_one_pow_eq_or ℤ n with e | e <;> rw [sign, e] at h <;> simpa using h
private theorem sign_sign (n : ℕ) (a : A) : sign n • sign n • a = a := by
  rcases neg_one_pow_eq_or ℤ n with e | e <;> rw [sign, e] <;> simp

theorem closed : Closed (sum : List A → A) := fun _ _ => ⟨_, rfl⟩
theorem wellDefined : WellDefined (sum : List A → A) := fun _ _ h => by rw [h]
theorem cancellative : Cancellative (sum : List A → A) := fun l m a b h => by
  rw [append, append, sum, sum] at h
  simpa using sign_cancel (add_left_cancel h)
theorem divisible : Divisible (sum : List A → A) := fun l m b => by
  refine ⟨sign l.length • (b - sum l) + sum m, ?_, fun y h => ?_⟩
  · show sum (l ++ _ :: m) = b
    rw [append, sum, add_sub_cancel_right, sign_sign]; abel
  · have h : sum (l ++ y :: m) = b := h
    rw [append, sum] at h
    rw [← h, add_sub_cancel_left, sign_sign]; abel
theorem malcev : Malcev (sum : List A → A) := fun a b => by simp [sum]
theorem ofFn (n : ℕ) (f : Fin n → A) : sum (List.ofFn f) = ∑ i : Fin n, sign i.1 • f i := by
  induction n with
  | zero => simp [sum]
  | succ n ih =>
    rw [List.ofFn_succ, sum, ih, Fin.sum_univ_succ, sub_eq_add_neg, ← Finset.sum_neg_distrib]
    congr 1
    · simp [sign]
    · refine Finset.sum_congr rfl fun i _ => ?_
      simp only [sign, Fin.val_succ, pow_succ, mul_neg, mul_one, neg_smul]
theorem medial : Medial (sum : List A → A) := fun m n a => by
  simp only [ofFn, Finset.smul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => smul_comm _ _ _

/-! What fails for any `a` that is not 0. -/

section
variable {a : A} (n : a ≠ 0)
include n
theorem not_absorbant : ¬ Absorbant (sum : List A → A) := fun ⟨z, h⟩ => by
  have h := h [z, a] (.head _)
  simp [sum] at h; exact n h
theorem not_idempotent : ¬ Idempotent (sum : List A → A) := fun h => n (by simpa [sum, List.replicate] using (h a 1).symm)
theorem not_replicationInvariant : ¬ ReplicationInvariant (sum : List A → A) := fun h =>
  n (by simpa [sum, List.replicate] using (h [a] 1 (List.cons_ne_nil _ _)).symm)
theorem not_nearUnanimity : ¬ NearUnanimity (sum : List A → A) := fun h =>
  n (by simpa [sum, List.replicate] using (h a 0 2 0 (Nat.le_refl 2)).symm)
theorem not_barycentricallyAssociative : ¬ BarycentricallyAssociative (sum : List A → A) := fun h =>
  n (by simpa [sum, List.replicate] using (h [] [a, 0] [] (List.cons_ne_nil _ _)).symm)
theorem not_totallySymmetric : ¬ TotallySymmetric (sum : List A → A) := fun h =>
  n (by simpa [sum] using (h [a] [a, a] (List.cons_ne_nil _ _) (List.cons_ne_nil _ _) (by simp)))
theorem not_conservative : ¬ Conservative (sum : List A → A) := fun h => by
  have := h [a, a] (List.cons_ne_nil _ _)
  simp [sum] at this; exact n this.symm
end

/-! What fails as soon as `a + a` is not 0. -/

section
variable {a : A} (n : a + a ≠ 0)
include n
private theorem other : -a ≠ a := fun h => n (by nth_rw 1 [← h]; exact neg_add_cancel a)
theorem not_commutative : ¬ Commutative (sum : List A → A) := fun h =>
  other n (by simpa [sum] using h [0, a] [a, 0] (.swap _ _ _))
theorem not_cyclic : ¬ Cyclic (sum : List A → A) := fun h => other n (by simpa [sum] using (h a [0]).symm)
theorem not_neutral (e : A) : ¬ Neutral (sum : List A → A) e := fun h => by
  have z : e = 0 := by simpa [sum] using (h.1 0).2
  subst z; exact other n (by simpa [sum] using (h.1 a).2)
theorem not_unital : ¬ Unital (sum : List A → A) := fun ⟨e, h, _⟩ => not_neutral n e h
theorem not_inversible : ¬ Inversible (sum : List A → A) := fun ⟨e, h, _⟩ => not_neutral n e h
theorem not_anticommutative : ¬ Anticommutative (sum : List A → A) := fun ⟨e, h, _⟩ => not_neutral n e h
theorem not_conical : ¬ Conical (sum : List A → A) := fun ⟨e, h, _⟩ => not_neutral n e h
theorem not_associative : ¬ Associative (sum : List A → A) := fun h =>
  n (by simpa [sum] using (h [] [a, 0] [a] (List.cons_ne_nil _ _)).symm)
theorem not_preassociative : ¬ Preassociative (sum : List A → A) := fun h =>
  n (by simpa [sum] using (h [] [a] [a, 0] [a] (List.cons_ne_nil _ _) (List.cons_ne_nil _ _) (by simp [sum])).symm)
theorem not_flexible : ¬ Flexible (sum : List A → A) := fun h => n (by simpa [sum] using (h a 0).symm)
end

end Odbas.Alternating
