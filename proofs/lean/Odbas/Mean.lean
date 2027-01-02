import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.List.Lemmas
import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Nat.Cast.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Odbas.PartialNary

/-! The mean of any number of numbers: their sum, divided by how many there are. With another function φ
in place of the numbers themselves, it is another mean: the logarithms give the geometric mean, and the
inverses give the harmonic mean. -/

namespace Odbas.Mean
variable {S : Type u} {K : Type v} [Field K]

/-- `c` is the mean: with `c` in place of each element of the list, the sum is the same. There is no mean
of an empty list. -/
def of (φ : S → K) (l : List S) (c : S) : Prop := l ≠ [] ∧ φ c * l.length = (l.map φ).sum

open PartialNary
variable [CharZero K] {φ : S → K} (i : Function.Injective φ)

omit [CharZero K] in
theorem one (a : S) : of φ [a] a := ⟨List.cons_ne_nil _ _, by simp⟩
omit [CharZero K] in
theorem two {a b c : S} : of φ [a, b] c ↔ φ c * 2 = φ a + φ b := by simp [of]
omit [CharZero K] in
theorem three {a b c d : S} : of φ [a, b, c] d ↔ φ d * 3 = φ a + φ b + φ c := by simp [of, add_assoc]
private theorem len {l : List S} (h : l ≠ []) : (l.length : K) ≠ 0 :=
  Nat.cast_ne_zero.mpr fun h' => h (List.length_eq_zero_iff.mp h')

private theorem nz : (2 : K) ≠ 0 := by exact_mod_cast (Nat.cast_ne_zero (R := K)).mpr (show (2 : ℕ) ≠ 0 by decide)

/-- It is enough that the quotient is one of the numbers of the set. -/
theorem closed (h : ∀ l : List S, l ≠ [] → ∃ c, φ c = (l.map φ).sum / l.length) : Closed (of φ) := fun l n => by
  obtain ⟨c, e⟩ := h l n; exact ⟨c, n, by rw [e, div_mul_cancel₀ _ (len n)]⟩
include i in
theorem wellDefined : WellDefined (of φ) := fun l _ _ _ e h k => by
  subst e; exact i (mul_right_cancel₀ (len h.1) (h.2.trans k.2.symm))
omit [CharZero K] in
theorem commutative : Commutative (of φ) := fun l m v h => by
  rw [of, of, (h.map φ).sum_eq, h.length_eq]
  exact and_congr_left fun _ => not_congr ⟨fun e => by subst e; exact List.nil_perm.mp h, fun e => by subst e; exact List.perm_nil.mp h⟩
omit [CharZero K] in
theorem cyclic : Cyclic (of φ) := fun a l v => commutative _ _ v (List.perm_append_singleton a l).symm
omit [CharZero K] in
theorem flexible : Flexible (of φ) := fun a b v =>
  exists_congr fun x => and_congr (commutative _ _ x (.swap _ _ _)) (commutative _ _ v (.swap _ _ _))
omit [CharZero K] in
theorem idempotent : Idempotent (of φ) := fun a n => ⟨by simp, by simp [mul_comm]⟩
include i in
theorem cancellative : Cancellative (of φ) := fun l m a b x h k => by
  have h := h.2; have k := k.2
  simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons, List.length_append, List.length_cons] at h k
  exact i (by linear_combination k - h)
theorem replicationInvariant : ReplicationInvariant (of φ) := fun l n h v => by
  have s : ∀ n, ((List.replicate n l).flatten.map φ).sum = n * (l.map φ).sum := fun n => by
    induction n with
    | zero => simp
    | succ n ih => rw [List.replicate_succ, List.flatten_cons, List.map_append, List.sum_append, ih]; push_cast; ring
  have len : (List.replicate (n + 1) l).flatten.length = (n + 1) * l.length := by simp
  have z : ((n + 1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr n.succ_ne_zero
  rw [of, of, s, len, Nat.cast_mul]
  refine and_congr (by simp [h]) ⟨fun e => mul_left_cancel₀ z (by linear_combination e), fun e => by linear_combination ((n + 1 : ℕ) : K) * e⟩
omit [CharZero K] in
theorem barycentricallyAssociative : BarycentricallyAssociative (of φ) := fun l m k b h e v => by
  have s : ((List.replicate m.length b).map φ).sum = (m.map φ).sum := by
    rw [← e.2]; simp [mul_comm]
  rw [of, of]
  simp only [List.map_append, List.sum_append, s, List.length_append, List.length_replicate]
  exact and_congr_left fun _ => by simp [h, List.length_pos_iff.mpr h |>.ne']
theorem medial : Medial (of φ) := fun m n a r c hr hc v => by
  have hr : ∀ i, φ (r i) * (n + 1 : ℕ) = ∑ j, φ (a i j) := fun i => by
    have := (hr i).2; rwa [List.length_ofFn, List.map_ofFn, List.sum_ofFn] at this
  have hc : ∀ j, φ (c j) * (m + 1 : ℕ) = ∑ i, φ (a i j) := fun j => by
    have := (hc j).2; rwa [List.length_ofFn, List.map_ofFn, List.sum_ofFn] at this
  have zm : ((m + 1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr m.succ_ne_zero
  have zn : ((n + 1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr n.succ_ne_zero
  have key : (∑ i, φ (r i)) * (n + 1 : ℕ) = (∑ j, φ (c j)) * (m + 1 : ℕ) := by
    rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_congr rfl fun i _ => hr i, Finset.sum_congr rfl fun j _ => hc j, Finset.sum_comm]
  rw [of, of, List.length_ofFn, List.length_ofFn, List.map_ofFn, List.map_ofFn, List.sum_ofFn, List.sum_ofFn]
  refine and_congr (by simp [List.ofFn_succ]) ⟨fun e => mul_right_cancel₀ zm ?_, fun e => mul_right_cancel₀ zn ?_⟩
  · simp only [Function.comp_apply] at e ⊢; rw [← key, ← e]; ring
  · simp only [Function.comp_apply] at e ⊢; rw [key, ← e]; ring
include i in
/-- Any one of the elements can be found from the others and the mean. -/
theorem divisible (s : ∀ l m : List S, ∀ b, ∃ x, φ x = φ b * (l.length + 1 + m.length) - (l.map φ).sum - (m.map φ).sum) :
    Divisible (of φ) := fun l m b => by
  obtain ⟨x, h⟩ := s l m b
  have all : ∀ y, of φ (l ++ y :: m) b ↔ φ y = φ b * (l.length + 1 + m.length) - (l.map φ).sum - (m.map φ).sum := fun y => by
    simp only [of, List.map_append, List.map_cons, List.sum_append, List.sum_cons, List.length_append, List.length_cons]
    push_cast
    exact ⟨fun ⟨_, e⟩ => by linear_combination -e, fun e => ⟨by simp, by rw [e]; ring⟩⟩
  exact ⟨x, (all x).mpr h, fun y k => cancellative i l m y x b k ((all x).mpr h)⟩

/-! What fails, with two different numbers `a` and `b`, and with the mean `v` of `a`, `b` and `b`. -/

section
variable {a b v : S} (n : a ≠ b) (h : φ v * 3 = φ a + 2 * φ b)
include i n
private theorem zero : φ a - φ b ≠ 0 := fun e => n (i (sub_eq_zero.mp e))
theorem not_unital : ¬ Unital (of φ) := fun ⟨e, k, _⟩ => by
  have all : ∀ x, x = e := fun x => i (by linear_combination two.mp (k.1 x).1)
  exact n ((all a).trans (all b).symm)
theorem not_inversible : ¬ Inversible (of φ) := fun ⟨e, k, _⟩ => by
  have all : ∀ x, x = e := fun x => i (by linear_combination two.mp (k.1 x).1)
  exact n ((all a).trans (all b).symm)
theorem not_anticommutative : ¬ Anticommutative (of φ) := fun ⟨e, k, _⟩ => by
  have all : ∀ x, x = e := fun x => i (by linear_combination two.mp (k.1 x).1)
  exact n ((all a).trans (all b).symm)
theorem not_conical : ¬ Conical (of φ) := fun ⟨e, k, _⟩ => by
  have all : ∀ x, x = e := fun x => i (by linear_combination two.mp (k.1 x).1)
  exact n ((all a).trans (all b).symm)
theorem not_absorbant : ¬ Absorbant (of φ) := fun ⟨z, k⟩ => by
  have all : ∀ x, x = z := fun x => i (by linear_combination -two.mp (k [z, x] (.head _)))
  exact n ((all a).trans (all b).symm)
theorem not_nearUnanimity : ¬ NearUnanimity (of φ) := fun k =>
  n (i (by linear_combination three.mp (k a b 2 0 (Nat.le_refl 2) : of φ [a, a, b] a)))
theorem not_malcev : ¬ Malcev (of φ) := fun k =>
  zero i n (by have := three.mp (k a b).1; exact mul_left_cancel₀ nz (by linear_combination -this))
include h
private theorem out : ¬ of φ [a, b] v := fun k => zero i n (by linear_combination 2 * h - 3 * two.mp k)
private theorem result : of φ [a, b, b] v := three.mpr (by linear_combination h)
theorem not_associative : ¬ Associative (of φ) := fun k => by
  obtain ⟨x, p, q⟩ := (k [a] [b, b] [] v (List.cons_ne_nil _ _)).mpr (result i n h)
  obtain rfl : x = b := i (mul_right_cancel₀ nz (by linear_combination two.mp p))
  exact out i n h q
theorem not_preassociative : ¬ Preassociative (of φ) := fun k =>
  out i n h ((k [a] [b] [b, b] [] (List.cons_ne_nil _ _) (List.cons_ne_nil _ _) (fun v => by
    rw [two]; simp only [of, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.length_singleton]
    exact ⟨fun e => by linear_combination 2 * e.2, fun e => ⟨List.cons_ne_nil _ _, mul_right_cancel₀ nz (by push_cast; linear_combination e)⟩⟩) v).mpr (result i n h))
theorem not_totallySymmetric : ¬ TotallySymmetric (of φ) := fun k =>
  out i n h ((k [a, b, b] [a, b] (List.cons_ne_nil _ _) (List.cons_ne_nil _ _) (by simp) v).mp (result i n h))
theorem not_conservative : ¬ Conservative (of φ) := fun k => by
  obtain ⟨w, p, m⟩ := k [a, b, b] (List.cons_ne_nil _ _)
  have p := three.mp p
  have z := zero i n
  simp only [List.mem_cons, List.not_mem_nil, or_false, or_self] at m
  rcases m with rfl | rfl
  · exact z (mul_left_cancel₀ nz (by linear_combination p))
  · exact z (by linear_combination -p)
end

include i in
/-- One number would have to be where there are none. -/
theorem not_divisible {a b : S} (h : ∀ x, φ x ≠ 2 * φ b - φ a) : ¬ Divisible (of φ) := fun k => by
  obtain ⟨x, e, _⟩ := k [] [a] b
  exact h x (by linear_combination -two.mp e)

/-! The mean is between the bounds of the numbers. -/

section
omit [CharZero K]
variable [LinearOrder K] [IsStrictOrderedRing K] {t : K} {l : List S}
theorem length_pos (n : l ≠ []) : (0 : K) < l.length := Nat.cast_pos.mpr (List.length_pos_iff.mpr n)
theorem le (h : ∀ x, φ x ≤ t) (n : l ≠ []) : (l.map φ).sum / l.length ≤ t := by
  rw [div_le_iff₀ (length_pos n)]; clear n
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, List.length_cons]; push_cast; linarith [h a]
theorem ge (h : ∀ x, t ≤ φ x) (n : l ≠ []) : t ≤ (l.map φ).sum / l.length := by
  rw [le_div_iff₀ (length_pos n)]; clear n
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, List.length_cons]; push_cast; linarith [h a]
theorem lt (h : ∀ x, φ x < t) (n : l ≠ []) : (l.map φ).sum / l.length < t := by
  have w : ∀ l : List S, (l.map φ).sum ≤ t * l.length := fun l => by
    induction l with
    | nil => simp
    | cons a l ih => simp only [List.map_cons, List.sum_cons, List.length_cons]; push_cast; linarith [h a]
  rw [div_lt_iff₀ (length_pos n)]
  cases l with
  | nil => exact absurd rfl n
  | cons a l => simp only [List.map_cons, List.sum_cons, List.length_cons]; push_cast; linarith [h a, w l]
theorem gt (h : ∀ x, t < φ x) (n : l ≠ []) : t < (l.map φ).sum / l.length := by
  have w : ∀ l : List S, t * l.length ≤ (l.map φ).sum := fun l => by
    induction l with
    | nil => simp
    | cons a l ih => simp only [List.map_cons, List.sum_cons, List.length_cons]; push_cast; linarith [h a]
  rw [lt_div_iff₀ (length_pos n)]
  cases l with
  | nil => exact absurd rfl n
  | cons a l => simp only [List.map_cons, List.sum_cons, List.length_cons]; push_cast; linarith [h a, w l]
end

end Odbas.Mean
