import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Odbas.NearMisses
import Odbas.Octonions

/-! The sum of any number of elements of an interval, which can be out of it; and the product of any number
of octonions or sedenions, which depends on the order in which they are multiplied. -/

namespace Odbas

/-! ### Sums of numbers of a part of ℝ -/

namespace PartSum
open PartialNary
variable {P : ℝ → Prop}

/-- The sum of the numbers in `l` is `c`. -/
abbrev sum (l : List {x // P x}) (c : {x // P x}) : Prop := (l.map (·.1)).sum = c.1

theorem wellDefined : WellDefined (sum (P := P)) := fun _ _ _ _ h k m => Subtype.ext (by rw [← k, ← m, h])
theorem neutral (h : P 0) : Neutral (sum (P := P)) ⟨0, h⟩ := ⟨fun a => by simp [sum], fun l m v _ => by simp [sum]⟩
theorem only (h : P 0) {e : {x // P x}} (k : Neutral (sum (P := P)) e) : e = ⟨0, h⟩ :=
  Subtype.ext (by simpa [sum] using (k.1 ⟨0, h⟩).1)
theorem unital (h : P 0) : Unital (sum (P := P)) := ⟨_, neutral h, fun _ => only h⟩
theorem cancellative : Cancellative (sum (P := P)) := fun l m a b x h k => Subtype.ext (by
  have := h.trans k.symm; simpa using this)
theorem commutative : Commutative (sum (P := P)) := fun _ _ _ h => by
  rw [sum, sum, (h.map _).sum_eq]
theorem flexible : Flexible (sum (P := P)) := fun a b v => by
  constructor <;> rintro ⟨x, h, k⟩ <;> refine ⟨x, ?_, ?_⟩ <;> simp [sum] at h k ⊢ <;> linarith
/-- Two elements whose sum is out of the part. -/
theorem not_closed {a : {x // P x}} (h : ¬ P (a.1 + a.1)) : ¬ Closed (sum (P := P)) := fun k => by
  obtain ⟨b, e⟩ := k [a, a] (by simp)
  have e : a.1 + a.1 = b.1 := by simpa [sum] using e
  exact h (e ▸ b.2)
theorem not_anticommutative {a : {x // P x}} (h : ¬ P (a.1 + a.1)) : ¬ Anticommutative (sum (P := P)) :=
  fun ⟨e, _, k⟩ => by
    obtain ⟨x, _, i, _⟩ := k a a
    have i : a.1 + a.1 = x.1 := by simpa [sum] using i
    exact h (i ▸ x.2)
theorem not_idempotent {a : {x // P x}} (h : a.1 ≠ 0) : ¬ Idempotent (sum (P := P)) := fun k =>
  h (by simpa [sum] using k a 1)
theorem not_idempotent_where_defined {a b : {x // P x}} (h : a.1 ≠ 0) (k : a.1 + a.1 = b.1) :
    ¬ WhereDefined.Idempotent (sum (P := P)) := fun i => h (by
  have := congrArg Subtype.val (i a 1 b (by simpa [sum] using k)); linarith)
theorem not_absorbant {a : {x // P x}} (h : a.1 ≠ 0) : ¬ Absorbant (sum (P := P)) := fun ⟨z, k⟩ =>
  h (by simpa [sum] using k [z, a] (by simp))
/-- When a part of the sum is never larger than all of it, one is defined if the other is. -/
theorem associative (h : P 0) (part : ∀ a b c, 0 ≤ a → 0 ≤ b → 0 ≤ c → P (a + b + c) → P b)
    (pos : ∀ a, P a → 0 ≤ a) : Associative (sum (P := P)) := fun l m k v _ => by
  have all (l : List {x // P x}) : 0 ≤ l.unattach.sum := List.sum_nonneg (by simpa using fun a h _ => pos a h)
  constructor
  · rintro ⟨x, i, j⟩
    simp [sum] at i j ⊢; linarith
  · intro j
    simp [sum] at j
    refine ⟨⟨m.unattach.sum, part _ _ _ (all l) (all m) (all k) ?_⟩, by simp [sum], ?_⟩
    · rw [add_assoc, j]; exact v.2
    · simpa [sum] using j
end PartSum

/-! ### Products of octonions and sedenions -/

namespace PairProduct
open Nary Hypercomplex
variable {B : Type} [Hypercomplex B]

/-- a₀ × (a₁ × (a₂ × …)) -/
abbrev product : List (Pairs B) → Pairs B := List.prod

theorem two (a b : Pairs B) : product [a, b] = a * b := by simp [product, List.prod_cons]
theorem closed : Closed (product (B := B)) := fun _ _ => ⟨_, rfl⟩
theorem wellDefined : WellDefined (product (B := B)) := fun _ _ h => by rw [h]
theorem neutral : Neutral (product (B := B)) 1 := ⟨fun a => by simp [two], fun l m _ => by
  induction l with
  | nil => exact one_mul _
  | cons a l ih =>
    by_cases h : l ++ m = []
    · rw [List.append_eq_nil_iff] at h; simp [product, h]
    · exact congrArg (a * ·) (ih h)⟩
theorem unital : Unital (product (B := B)) := ⟨1, neutral, fun e h => by simpa [two] using (h.1 1).1⟩
theorem flexible (h : Binary.Flexible ((· * ·) : Pairs B → Pairs B → Pairs B)) : Flexible (product (B := B)) :=
  fun a b => by simpa [two] using h a b
theorem absorbant : Absorbant (product (B := B)) := ⟨0, fun l h => by
  induction l with
  | nil => cases h
  | cons a l ih =>
    rw [product, List.prod_cons]
    rcases List.mem_cons.mp h with h | h
    · rw [← h, zero_mul]
    · rw [show l.prod = 0 from ih h, mul_zero]⟩
theorem not_cancellative : ¬ Cancellative (product (B := B)) := fun h =>
  one_ne_zero (h [0] [] (1 : Pairs B) 0 (by simp [product]))
theorem not_idempotent : ¬ Idempotent (product (B := B)) := fun h =>
  two_ne (B := B) (by
    have e : (1 + 1 : Pairs B) * (1 + 1) = 1 + 1 := by simpa using h (1 + 1) 1
    rw [mul_add, mul_one] at e; exact add_eq_left.mp e)
theorem not_inversible : ¬ Inversible (product (B := B)) := fun ⟨e, n, h⟩ => by
  obtain ⟨b, k, _⟩ := h 0
  rw [two, zero_mul] at k
  have i := (n.1 1).1; rw [two, one_mul, ← k] at i; exact zero_ne_one i
theorem not_anticommutative : ¬ Anticommutative (product (B := B)) := fun ⟨e, n, h⟩ => by
  have k := h 0 0
  rw [two, two, zero_mul, zero_mul] at k
  have i := (n.1 1).1; rw [two, one_mul, ← k] at i; exact zero_ne_one i
theorem not_commutative (h : ¬ Binary.Commutative ((· * ·) : Pairs B → Pairs B → Pairs B)) :
    ¬ Commutative (product (B := B)) := fun k => h fun a b => by
  simpa [two] using k [a, b] [b, a] (.swap b a [])
theorem not_associative (h : ¬ Binary.Associative ((· * ·) : Pairs B → Pairs B → Pairs B)) :
    ¬ Associative (product (B := B)) := fun k => h fun a b c => by
  simpa [product] using k [] [a, b] [c] (by simp)
end PairProduct

end Odbas
