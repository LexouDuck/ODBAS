import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.SpecificGroups.Alternating
import Odbas.Binary

/-! What holds in every group, and what fails in a group as soon as it has some elements.

Most properties of a group are settled by two questions: is there an element which is not its own
inverse (`h : x * x ≠ 1`), and are there two which do not commute (`h : x * y ≠ y * x`)? -/

namespace Odbas.Groups
open Binary
variable {G : Type*} [Group G]

/-! ### In every group -/

theorem closed : Closed ((· * ·) : G → G → G) := fun _ _ => ⟨_, rfl⟩
theorem wellDefined : WellDefined ((· * ·) : G → G → G) := by
  rintro a b c d rfl rfl; rfl
theorem associative : Associative ((· * ·) : G → G → G) := mul_assoc
theorem neutral : Neutral ((· * ·) : G → G → G) 1 := fun a => ⟨mul_one a, one_mul a⟩
theorem only {e : G} (h : Neutral ((· * ·) : G → G → G) e) : e = 1 :=
  (one_mul e).symm.trans (h 1).1
theorem unital : Unital ((· * ·) : G → G → G) := ⟨1, neutral, fun _ => only⟩
theorem inversible : Inversible ((· * ·) : G → G → G) :=
  ⟨1, neutral, fun a => ⟨a⁻¹, mul_inv_cancel a, inv_mul_cancel a⟩⟩
theorem leftCancellative : LeftCancellative ((· * ·) : G → G → G) := fun _ _ _ => mul_left_cancel
theorem rightCancellative : RightCancellative ((· * ·) : G → G → G) := fun _ _ _ => mul_right_cancel
theorem uniquelyRegular : UniquelyRegular ((· * ·) : G → G → G) := fun a =>
  ⟨a⁻¹, ⟨by simp, by simp⟩, fun y ⟨h, _⟩ => by
    have h : a * y * a = a := h
    exact eq_inv_of_mul_eq_one_right (mul_eq_right.mp h)⟩
theorem leftDivisible : LeftDivisible ((· * ·) : G → G → G) := fun a b =>
  ⟨b * a⁻¹, by simp, fun _ h => eq_mul_inv_of_mul_eq h⟩
theorem rightDivisible : RightDivisible ((· * ·) : G → G → G) := fun a b =>
  ⟨a⁻¹ * b, by simp, fun _ h => eq_inv_mul_of_mul_eq h⟩
theorem power_eq (a : G) (n : ℕ) : power ((· * ·) : G → G → G) a n = a ^ (n + 1) := by
  induction n with
  | zero => exact (pow_one a).symm
  | succ n ih => exact (congrArg (· * a) ih).trans (pow_succ a (n + 1)).symm
/-- In a finite group, the powers of an element come back to 1. -/
theorem periodic [Finite G] : Periodic ((· * ·) : G → G → G) := ⟨1, neutral, fun a => by
  obtain ⟨n, h, e⟩ := isOfFinOrder_iff_pow_eq_one.mp (isOfFinOrder_of_finite a)
  exact ⟨n - 1, by rw [power_eq, Nat.sub_add_cancel h, e]⟩⟩

/-! ### With an element which is not its own inverse -/

section
variable {x : G} (h : x * x ≠ 1)
include h

theorem ne_one : x ≠ 1 := fun e => h (by rw [e, one_mul])
theorem not_anticommutative : ¬ Anticommutative ((· * ·) : G → G → G) := fun ⟨e, n, k⟩ => h <| by
  have k : x * 1 * (1 * x) = e := k x 1
  rwa [mul_one, one_mul, only n] at k
theorem not_leftAnticommutative : ¬ LeftAnticommutative ((· * ·) : G → G → G) :=
  fun ⟨e, n, k⟩ => h <| by
    obtain ⟨c, ⟨h1, _⟩, h2⟩ := k x
    have h1 : x * c = e := h1
    have h2 : 1 * x = c * 1 := h2 1
    rw [one_mul, mul_one] at h2
    rwa [← h2, only n] at h1
theorem not_rightAnticommutative : ¬ RightAnticommutative ((· * ·) : G → G → G) :=
  fun ⟨e, n, k⟩ => h <| by
    obtain ⟨c, ⟨h1, _⟩, h2⟩ := k x
    have h1 : x * c = e := h1
    have h2 : x * 1 = 1 * c := h2 1
    rw [one_mul, mul_one] at h2
    rwa [← h2, only n] at h1
theorem not_unipotent : ¬ Unipotent ((· * ·) : G → G → G) := fun k =>
  h ((k x 1).trans (one_mul 1))
theorem not_idempotent : ¬ Idempotent ((· * ·) : G → G → G) := fun k =>
  ne_one h (mul_eq_left.mp (k x))
theorem not_conservative : ¬ Conservative ((· * ·) : G → G → G) := fun k =>
  ne_one h (mul_eq_left.mp ((k x x).elim id id))
theorem not_leftAbsorbant : ¬ LeftAbsorbant ((· * ·) : G → G → G) := fun ⟨_, k⟩ =>
  ne_one h (mul_eq_left.mp (k x))
theorem not_rightAbsorbant : ¬ RightAbsorbant ((· * ·) : G → G → G) := fun ⟨_, k⟩ =>
  ne_one h (mul_eq_right.mp (k x))
theorem not_leftZeropotent : ¬ LeftZeropotent ((· * ·) : G → G → G) := fun k =>
  ne_one h (mul_eq_right.mp (k 1 x))
theorem not_rightZeropotent : ¬ RightZeropotent ((· * ·) : G → G → G) := fun k =>
  ne_one h (mul_eq_left.mp (k 1 x))
theorem not_leftUnar : ¬ LeftUnar ((· * ·) : G → G → G) := fun k =>
  ne_one h (mul_left_cancel (k 1 x 1))
theorem not_rightUnar : ¬ RightUnar ((· * ·) : G → G → G) := fun k =>
  ne_one h (mul_right_cancel (k 1 x 1))
theorem not_leftZero : ¬ LeftZero ((· * ·) : G → G → G) := fun k =>
  ne_one h (mul_eq_left.mp (k 1 x))
theorem not_rightZero : ¬ RightZero ((· * ·) : G → G → G) := fun k =>
  ne_one h (mul_eq_right.mp (k x 1))
theorem not_leftAutodistributive : ¬ LeftAutodistributive ((· * ·) : G → G → G) := fun k => by
  have k : x * (1 * 1) = x * 1 * (x * 1) := k x 1 1
  simp only [mul_one] at k; exact ne_one h (left_eq_mul.mp k)
theorem not_rightAutodistributive : ¬ RightAutodistributive ((· * ·) : G → G → G) := fun k => by
  have k : 1 * 1 * x = 1 * x * (1 * x) := k x 1 1
  simp only [one_mul] at k; exact ne_one h (left_eq_mul.mp k)
theorem not_central : ¬ Central ((· * ·) : G → G → G) := fun k => by
  have k : 1 * 1 * (1 * x) = 1 := k 1 1 x
  simp only [one_mul] at k; exact ne_one h k

end

/-! ### With two elements which do not commute -/

section
variable {x y : G} (h : x * y ≠ y * x)
include h

theorem not_commutative : ¬ Commutative ((· * ·) : G → G → G) := fun k => h (k x y)
theorem not_leftSemimedial : ¬ LeftSemimedial ((· * ·) : G → G → G) := fun k => h <| by
  have k : x * x * (y * 1) = x * y * (x * 1) := k x y 1
  simp only [mul_one, mul_assoc] at k; exact mul_left_cancel k
theorem not_rightSemimedial : ¬ RightSemimedial ((· * ·) : G → G → G) := fun k => h.symm <| by
  have k : 1 * y * (x * x) = 1 * x * (y * x) := k x 1 y
  simp only [one_mul, ← mul_assoc] at k; exact mul_right_cancel k
theorem not_medial : ¬ Medial ((· * ·) : G → G → G) := fun k =>
  not_leftSemimedial h fun a b c => k a a b c

end

/-- When there are none, on the contrary. -/
theorem medial {G : Type*} [CommGroup G] : Medial ((· * ·) : G → G → G) := mul_mul_mul_comm

/-! ### The permutations that commute with all the others -/

section
open Equiv
variable {A : Type*} [DecidableEq A]

/-- If s moves i, then t, which moves s(i) but not i, does not commute with s. -/
theorem eq_one_of_commute {s : Perm A} (h : ∀ i j : A, i ≠ j → ∃ t : Perm A, s * t = t * s ∧ t i = i ∧ t j ≠ j) :
    s = 1 := by
  ext i
  by_contra m
  obtain ⟨t, c, hi, hj⟩ := h i (s i) (fun e => m e.symm)
  have := congrFun (congrArg DFunLike.coe c) i
  simp only [Perm.mul_apply, hi] at this
  exact hj this.symm

theorem symmetric_centerless (n : ℕ) (h : n ≠ 2) :
    Centerless ((· * ·) : Perm (Fin n) → Perm (Fin n) → Perm (Fin n)) := ⟨1, neutral, fun s c => by
  rcases Nat.lt_or_ge n 3 with l | l
  · have : Subsingleton (Fin n) := by
      refine ⟨fun a b => Fin.ext ?_⟩; omega
    exact Subsingleton.elim _ _
  refine eq_one_of_commute fun i j n => ?_
  obtain ⟨k, hk⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (s := {i, j}) (t := Finset.univ) (by rw [Finset.card_pair n, Finset.card_univ, Fintype.card_fin]; omega)
  simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_and, not_or] at hk
  exact ⟨swap j k, c _, swap_apply_of_ne_of_ne n (Ne.symm hk.1), by
    rw [swap_apply_left]; exact hk.2⟩⟩

theorem alternating_centerless (n : ℕ) [Fact (2 ≤ n)] (h : n ≠ 3) :
    Centerless ((· * ·) : alternatingGroup (Fin n) → alternatingGroup (Fin n) → alternatingGroup (Fin n)) :=
  ⟨1, neutral, fun s c => by
  have two : 2 ≤ n := Fact.out
  rcases Nat.lt_or_ge n 3 with l | l
  · obtain rfl : n = 2 := by omega
    revert s; decide
  refine Subtype.ext (eq_one_of_commute fun i j n' => ?_)
  obtain ⟨k, hk⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (s := {i, j}) (t := Finset.univ) (by rw [Finset.card_pair n', Finset.card_univ, Fintype.card_fin]; omega)
  simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_and, not_or] at hk
  obtain ⟨m, hm⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (s := {i, j, k}) (t := Finset.univ) (by
      have := Finset.card_le_three (a := i) (b := j) (c := k)
      rw [Finset.card_univ, Fintype.card_fin]; omega)
  simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_and, not_or] at hm
  have even : swap j k * swap k m ∈ alternatingGroup (Fin n) := by
    rw [Perm.mem_alternatingGroup, map_mul, Perm.sign_swap (Ne.symm hk.2), Perm.sign_swap (Ne.symm hm.2.2)]; rfl
  refine ⟨swap j k * swap k m, congrArg Subtype.val (c ⟨_, even⟩), ?_, ?_⟩
  · rw [Perm.mul_apply, swap_apply_of_ne_of_ne (Ne.symm hk.1) (Ne.symm hm.1),
      swap_apply_of_ne_of_ne n' (Ne.symm hk.1)]
  · rw [Perm.mul_apply, swap_apply_of_ne_of_ne (Ne.symm hk.2) (Ne.symm hm.2.1), swap_apply_left]
    exact hk.2⟩
end


end Odbas.Groups
