import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.Ring.Rat
import Mathlib.Data.Finset.Max
import Mathlib.Data.List.OfFn
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Odbas.PartialNary

/-! The median of any number of numbers: the one in the middle once they are sorted, or halfway between the
two in the middle. Nothing needs to be sorted here: the numbers in the middle are found by counting how many
are less than them. -/

namespace Odbas.Median
variable {S : Type u} {K : Type v} [Field K] [LinearOrder K]

/-- How many numbers of the list are less than `x`. -/
def less (φ : S → K) (l : List S) (x : S) : ℕ := l.countP fun y => φ y < φ x
/-- How many numbers of the list are `x` or less. -/
def upTo (φ : S → K) (l : List S) (x : S) : ℕ := l.countP fun y => φ y ≤ φ x
/-- The one in the middle, and the first of the two when there are two. -/
def Low (φ : S → K) (l : List S) (x : S) : Prop := x ∈ l ∧ 2 * less φ l x < l.length ∧ l.length ≤ 2 * upTo φ l x
/-- The one in the middle, and the second of the two when there are two. -/
def High (φ : S → K) (l : List S) (x : S) : Prop := x ∈ l ∧ 2 * less φ l x ≤ l.length ∧ l.length < 2 * upTo φ l x
/-- `c` is halfway between the two in the middle. -/
def of (φ : S → K) (l : List S) (c : S) : Prop := ∃ x y, Low φ l x ∧ High φ l y ∧ φ x + φ y = 2 * φ c

instance [DecidableEq S] (φ : S → K) (l : List S) (x : S) : Decidable (Low φ l x) := inferInstanceAs (Decidable (_ ∧ _ ∧ _))
instance [DecidableEq S] (φ : S → K) (l : List S) (x : S) : Decidable (High φ l x) := inferInstanceAs (Decidable (_ ∧ _ ∧ _))
instance [DecidableEq S] [Fintype S] (φ : S → K) (l : List S) (x : S) : Decidable (of φ l x) :=
  inferInstanceAs (Decidable (∃ _ _, _ ∧ _ ∧ _))

variable {φ : S → K}

/-! There is always one number in the middle, and only one. -/

theorem before {l : List S} {x y : S} (h : φ x < φ y) : upTo φ l x ≤ less φ l y :=
  List.countP_mono_left fun z _ k => by simp only [decide_eq_true_eq] at k ⊢; exact k.trans_lt h
theorem after {l : List S} {x : S} (h : 0 < less φ l x) : ∃ y ∈ l, φ y < φ x ∧ less φ l x ≤ upTo φ l y := by
  classical
  obtain ⟨z, hz, k⟩ := List.countP_pos_iff.mp h
  have k : φ z < φ x := by simpa using k
  obtain ⟨y, hy, m⟩ := Finset.exists_max_image (l.toFinset.filter fun y => φ y < φ x) φ ⟨z, by simp [hz, k]⟩
  simp only [Finset.mem_filter, List.mem_toFinset] at hy m
  exact ⟨y, hy.1, hy.2, List.countP_mono_left fun w hw k => by simp only [decide_eq_true_eq] at k ⊢; exact m w ⟨hw, k⟩⟩
/-- The first number that has enough numbers up to it. -/
theorem first (l : List S) (h : l ≠ []) (Q : ℕ → Prop) (zero : ¬ Q 0) (all : Q l.length) (mono : ∀ m n, m ≤ n → Q m → Q n) :
    ∃ x ∈ l, ¬ Q (less φ l x) ∧ Q (upTo φ l x) := by
  classical
  obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil l h
  obtain ⟨t, ht, top⟩ := Finset.exists_max_image l.toFinset φ ⟨a, by simpa using ha⟩
  simp only [List.mem_toFinset] at ht top
  have full : Q (upTo φ l t) := by
    rwa [upTo, List.countP_eq_length.mpr fun y hy => by simpa using top y hy]
  obtain ⟨x, hx, m⟩ := Finset.exists_min_image (l.toFinset.filter fun y => Q (upTo φ l y)) φ ⟨t, by simp [ht, full]⟩
  simp only [Finset.mem_filter, List.mem_toFinset] at hx m
  refine ⟨x, hx.1, fun q => ?_, hx.2⟩
  obtain ⟨y, hy, k, c⟩ := after (φ := φ) (l := l) (x := x) (Nat.pos_of_ne_zero fun z => zero (z ▸ q))
  exact absurd (m y ⟨hy, mono _ _ c q⟩) (not_le.mpr k)
theorem low_exists {l : List S} (h : l ≠ []) : ∃ x, Low φ l x := by
  have p := List.length_pos_iff.mpr h
  obtain ⟨x, hx, a, b⟩ := first (φ := φ) l h (fun n => l.length ≤ 2 * n) (by omega) (by omega) (by intros; omega)
  exact ⟨x, hx, not_le.mp a, b⟩
theorem high_exists {l : List S} (h : l ≠ []) : ∃ x, High φ l x := by
  have p := List.length_pos_iff.mpr h
  obtain ⟨x, hx, a, b⟩ := first (φ := φ) l h (fun n => l.length < 2 * n) (by omega) (by omega) (by intros; omega)
  exact ⟨x, hx, not_lt.mp a, b⟩
theorem low_unique {l : List S} {x y : S} (h : Low φ l x) (k : Low φ l y) : φ x = φ y := by
  rcases lt_trichotomy (φ x) (φ y) with c | c | c
  · have := before (l := l) c; have := h.2.2; have := k.2.1; omega
  · exact c
  · have := before (l := l) c; have := k.2.2; have := h.2.1; omega
theorem high_unique {l : List S} {x y : S} (h : High φ l x) (k : High φ l y) : φ x = φ y := by
  rcases lt_trichotomy (φ x) (φ y) with c | c | c
  · have := before (l := l) c; have := h.2.2; have := k.2.1; omega
  · exact c
  · have := before (l := l) c; have := k.2.2; have := h.2.1; omega

open PartialNary
variable [IsStrictOrderedRing K] (i : Function.Injective φ)

omit [IsStrictOrderedRing K] in
theorem closed (h : ∀ a b, ∃ c, φ a + φ b = 2 * φ c) : Closed (of φ) := fun l n => by
  obtain ⟨x, hx⟩ := low_exists (φ := φ) n; obtain ⟨y, hy⟩ := high_exists (φ := φ) n
  obtain ⟨c, hc⟩ := h x y; exact ⟨c, x, y, hx, hy, hc⟩
include i in
theorem wellDefined : WellDefined (of φ) := fun l _ a b e h k => by
  subst e
  obtain ⟨x, y, h, h', e⟩ := h; obtain ⟨z, w, k, k', f⟩ := k
  exact i (by linarith [low_unique h k, high_unique h' k'])
theorem one (a : S) : of φ [a] a := ⟨a, a, by simp [Low, less, upTo], by simp [High, less, upTo], (two_mul _).symm⟩
theorem two {a b c : S} : of φ [a, b] c ↔ φ a + φ b = 2 * φ c := by
  have le {a b : S} (h : φ a ≤ φ b) : Low φ [a, b] a ∧ High φ [a, b] b := by
    constructor
    · simp [Low, less, upTo, List.countP_cons, not_lt.mpr h]
    · simp [High, less, upTo, List.countP_cons, h]; split_ifs <;> omega
  have le' {a b : S} (h : φ b ≤ φ a) : Low φ [a, b] b ∧ High φ [a, b] a := by
    constructor
    · simp [Low, less, upTo, List.countP_cons, not_lt.mpr h]
    · simp [High, less, upTo, List.countP_cons, h]; split_ifs <;> omega
  constructor
  · rintro ⟨x, y, hx, hy, e⟩
    rcases le_total (φ a) (φ b) with h | h
    · linarith [low_unique hx (le h).1, high_unique hy (le h).2]
    · linarith [low_unique hx (le' h).1, high_unique hy (le' h).2]
  · intro e
    rcases le_total (φ a) (φ b) with h | h
    · exact ⟨a, b, (le h).1, (le h).2, e⟩
    · exact ⟨b, a, (le' h).1, (le' h).2, by rw [add_comm]; exact e⟩
omit [IsStrictOrderedRing K] in
theorem commutative : Commutative (of φ) := fun l m v h => by
  simp only [of, Low, High, less, upTo, h.countP_eq, h.length_eq, h.mem_iff]
omit [IsStrictOrderedRing K] in
theorem cyclic : Cyclic (of φ) := fun a l v => commutative _ _ v (List.perm_append_singleton a l).symm
omit [IsStrictOrderedRing K] in
theorem flexible : Flexible (of φ) := fun a b v =>
  exists_congr fun x => and_congr (commutative _ _ x (.swap _ _ _)) (commutative _ _ v (.swap _ _ _))
theorem idempotent : Idempotent (of φ) := fun a n => by
  refine ⟨a, a, ⟨?_, ?_⟩, ⟨?_, ?_⟩, (two_mul _).symm⟩ <;> simp [less, upTo, List.countP_replicate] <;> omega
theorem nearUnanimity : NearUnanimity (of φ) := fun a b m n h => by
  have len : (List.replicate m a ++ b :: List.replicate n a).length = m + n + 1 := by simp; omega
  have lo : less φ (List.replicate m a ++ b :: List.replicate n a) a ≤ 1 := by
    simp only [less, List.countP_append, List.countP_cons, List.countP_replicate]; simp; split_ifs <;> omega
  have hi : m + n ≤ upTo φ (List.replicate m a ++ b :: List.replicate n a) a := by
    simp only [upTo, List.countP_append, List.countP_cons, List.countP_replicate]; simp
  have mem : a ∈ List.replicate m a ++ b :: List.replicate n a := by
    rcases Nat.eq_zero_or_pos m with rfl | k
    · exact List.mem_cons_of_mem _ (List.mem_replicate.mpr ⟨by omega, rfl⟩)
    · exact List.mem_append_left _ (List.mem_replicate.mpr ⟨k.ne', rfl⟩)
  exact ⟨a, a, ⟨mem, by omega, by omega⟩, ⟨mem, by omega, by omega⟩, (two_mul _).symm⟩
omit [IsStrictOrderedRing K] in
theorem replicationInvariant : ReplicationInvariant (of φ) := fun l n h v => by
  have count (p : S → Bool) : ∀ n, (List.replicate n l).flatten.countP p = n * l.countP p := fun n => by
    induction n with
    | zero => simp
    | succ n ih => rw [List.replicate_succ, List.flatten_cons, List.countP_append, ih]; ring
  have len : (List.replicate (n + 1) l).flatten.length = (n + 1) * l.length := by simp
  have mem (x : S) : x ∈ (List.replicate (n + 1) l).flatten ↔ x ∈ l := by simp
  refine exists_congr fun x => exists_congr fun y => and_congr ?_ (and_congr_left fun _ => ?_)
  · simp only [Low, less, upTo, count, len, mem]
    refine and_congr_right fun _ => and_congr ?_ ?_
    · rw [show 2 * ((n + 1) * l.countP fun y => φ y < φ x) = (n + 1) * (2 * l.countP fun y => φ y < φ x) by ring]
      exact Nat.mul_lt_mul_left n.succ_pos
    · rw [show 2 * ((n + 1) * l.countP fun y => φ y ≤ φ x) = (n + 1) * (2 * l.countP fun y => φ y ≤ φ x) by ring]
      exact Nat.mul_le_mul_left_iff n.succ_pos
  · simp only [High, less, upTo, count, len, mem]
    refine and_congr_right fun _ => and_congr ?_ ?_
    · rw [show 2 * ((n + 1) * l.countP fun z => φ z < φ y) = (n + 1) * (2 * l.countP fun z => φ z < φ y) by ring]
      exact Nat.mul_le_mul_left_iff n.succ_pos
    · rw [show 2 * ((n + 1) * l.countP fun z => φ z ≤ φ y) = (n + 1) * (2 * l.countP fun z => φ z ≤ φ y) by ring]
      exact Nat.mul_lt_mul_left n.succ_pos

/-! What fails, with the numbers 0, 1, …, 12, or others that are as far from each other. -/

section
variable {e : Fin 13 → S} (lt : ∀ a b, φ (e a) < φ (e b) ↔ a < b) (le : ∀ a b, φ (e a) ≤ φ (e b) ↔ a ≤ b)
  (half : ∀ a b c, φ (e a) + φ (e b) = 2 * φ (e c) ↔ a.1 + b.1 = 2 * c.1)

abbrev num (k : Fin 13) : ℚ := (k.1 : ℚ)
/-- The same with the numbers from 0 to 12 themselves. -/
def small (l : List (Fin 13)) (c : Fin 13) : Prop :=
  ∃ x y, (x ∈ l ∧ 2 * (l.countP (· < x)) < l.length ∧ l.length ≤ 2 * l.countP (· ≤ x)) ∧
    (y ∈ l ∧ 2 * (l.countP (· < y)) ≤ l.length ∧ l.length < 2 * l.countP (· ≤ y)) ∧ x.1 + y.1 = 2 * c.1
instance (l : List (Fin 13)) (c : Fin 13) : Decidable (small l c) := inferInstanceAs (Decidable (∃ _ _, _ ∧ _ ∧ _))

include lt le half
omit [IsStrictOrderedRing K]
theorem move (l : List (Fin 13)) (c : Fin 13) : of φ (l.map e) (e c) ↔ small l c := by
  have inj : ∀ a b, e a = e b → a = b := fun a b h =>
    le_antisymm ((le a b).mp (by rw [h])) ((le b a).mp (by rw [h]))
  have mem : ∀ x, e x ∈ l.map e ↔ x ∈ l := fun x => by
    rw [List.mem_map]; exact ⟨fun ⟨y, h, k⟩ => inj _ _ k ▸ h, fun h => ⟨x, h, rfl⟩⟩
  have less' : ∀ x, less φ (l.map e) (e x) = l.countP (· < x) := fun x => by
    rw [less, List.countP_map]; exact List.countP_congr fun y _ => by simp [lt]
  have upTo' : ∀ x, upTo φ (l.map e) (e x) = l.countP (· ≤ x) := fun x => by
    rw [upTo, List.countP_map]; exact List.countP_congr fun y _ => by simp [le]
  constructor
  · rintro ⟨x, y, h, k, m⟩
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp h.1; obtain ⟨y, _, rfl⟩ := List.mem_map.mp k.1
    simp only [Low, High, less', upTo', mem, List.length_map] at h k
    exact ⟨x, y, h, k, (half _ _ _).mp m⟩
  · rintro ⟨x, y, h, k, m⟩
    exact ⟨e x, e y, by simpa only [Low, less', upTo', mem, List.length_map] using h,
      by simpa only [High, less', upTo', mem, List.length_map] using k, (half _ _ _).mpr m⟩
private theorem yes (l : List (Fin 13)) (c : Fin 13) (h : small l c) : of φ (l.map e) (e c) := (move lt le half l c).mpr h
private theorem no (l : List (Fin 13)) (c : Fin 13) (h : ¬ small l c) : ¬ of φ (l.map e) (e c) := h ∘ (move lt le half l c).mp

theorem not_totallySymmetric : ¬ TotallySymmetric (of φ) := fun h =>
  no lt le half [0, 2] 0 (by decide) ((h (List.map e [0, 0, 2]) (List.map e [0, 2]) (List.cons_ne_nil _ _) (List.cons_ne_nil _ _)
    (by simp) _).mp (yes lt le half [0, 0, 2] 0 (by decide)))
theorem not_malcev : ¬ Malcev (of φ) := fun h => no lt le half [0, 0, 2] 2 (by decide) (h (e 0) (e 2)).1
theorem not_associative : ¬ Associative (of φ) := fun h =>
  no lt le half [0, 2, 4, 12] 2 (by decide) ((h (List.map e [0]) (List.map e [2, 4, 12]) [] (e 2) (List.cons_ne_nil _ _)).mp
    ⟨e 4, yes lt le half [2, 4, 12] 4 (by decide), yes lt le half [0, 4] 2 (by decide)⟩)
theorem not_barycentricallyAssociative : ¬ BarycentricallyAssociative (of φ) := fun h =>
  no lt le half [0, 2, 4, 12] 4 (by decide) ((h (List.map e [0]) (List.map e [2, 4, 12]) [] (e 4) (List.cons_ne_nil _ _)
    (yes lt le half [2, 4, 12] 4 (by decide)) (e 4)).mp (yes lt le half [0, 4, 4, 4] 4 (by decide)))
theorem not_medial : ¬ Medial (of φ) := fun h =>
  no lt le half [1, 3, 2] 3 (by decide) ((h 2 2 (fun i j => e ((![![1, 0, 2], ![0, 3, 3], ![3, 3, 1]] : Fin 3 → Fin 3 → Fin 13) i j))
    (fun i => e ((![1, 3, 3] : Fin 3 → Fin 13) i)) (fun j => e ((![1, 3, 2] : Fin 3 → Fin 13) j))
    (fun i => match i with
      | 0 => yes lt le half [1, 0, 2] 1 (by decide)
      | 1 => yes lt le half [0, 3, 3] 3 (by decide)
      | 2 => yes lt le half [3, 3, 1] 3 (by decide))
    (fun j => match j with
      | 0 => yes lt le half [1, 0, 3] 1 (by decide)
      | 1 => yes lt le half [0, 3, 3] 3 (by decide)
      | 2 => yes lt le half [2, 3, 1] 2 (by decide)) (e 3)).mp (yes lt le half [1, 3, 3] 3 (by decide)))
theorem not_cancellative : ¬ Cancellative (of φ) := fun h => by
  have := h (List.map e [0, 1]) [] (e 2) (e 3) (e 1) (yes lt le half [0, 1, 2] 1 (by decide)) (yes lt le half [0, 1, 3] 1 (by decide))
  exact absurd ((le 3 2).mp (by rw [this])) (by decide)
theorem not_divisible : ¬ Divisible (of φ) := fun h => by
  obtain ⟨x, _, k⟩ := h (List.map e [0, 1]) [] (e 1)
  have : e 2 = e 3 := (k _ (yes lt le half [0, 1, 2] 1 (by decide))).trans (k _ (yes lt le half [0, 1, 3] 1 (by decide))).symm
  exact absurd ((le 3 2).mp (by rw [this])) (by decide)

include i
variable [IsStrictOrderedRing K]
private theorem same {l : List S} {c : S} (h : of φ l c) (v : S) : of φ l v ↔ v = c :=
  ⟨fun k => wellDefined i l l v c rfl k h, fun k => k ▸ h⟩
theorem not_preassociative : ¬ Preassociative (of φ) := fun h =>
  no lt le half [0, 2, 4, 12] 2 (by decide) ((h (List.map e [0]) (List.map e [2, 4, 12]) (List.map e [4]) []
    (List.cons_ne_nil _ _) (List.cons_ne_nil _ _) (fun v => (same i lt le half (yes lt le half [2, 4, 12] 4 (by decide)) v).trans
      (same i lt le half (yes lt le half [4] 4 (by decide)) v).symm) (e 2)).mpr (yes lt le half [0, 4] 2 (by decide)))
theorem not_conservative : ¬ Conservative (of φ) := fun h => by
  obtain ⟨v, k, m⟩ := h (List.map e [0, 2]) (List.cons_ne_nil _ _)
  rw [(same i lt le half (yes lt le half [0, 2] 1 (by decide)) v).mp k] at m
  obtain ⟨x, hx, k⟩ := List.mem_map.mp m
  have : x = 1 := le_antisymm ((le x 1).mp (by rw [k])) ((le 1 x).mp (by rw [k]))
  rw [this] at hx; exact absurd hx (by decide)
theorem not_absorbant : ¬ Absorbant (of φ) := fun ⟨z, h⟩ => by
  have all : ∀ x, φ x = φ z := fun x => by linarith [two.mp (h [z, x] (.head _))]
  exact absurd ((le 1 0).mp (by rw [all, all (e 0)])) (by decide)
theorem not_neutral (c : S) : ¬ Neutral (of φ) c := fun h => by
  have all : ∀ x, φ x = φ c := fun x => by linarith [two.mp (h.1 x).1]
  exact absurd ((le 1 0).mp (by rw [all, all (e 0)])) (by decide)
theorem not_unital : ¬ Unital (of φ) := fun ⟨c, h, _⟩ => not_neutral i lt le half c h
theorem not_inversible : ¬ Inversible (of φ) := fun ⟨c, h, _⟩ => not_neutral i lt le half c h
theorem not_anticommutative : ¬ Anticommutative (of φ) := fun ⟨c, h, _⟩ => not_neutral i lt le half c h
theorem not_conical : ¬ Conical (of φ) := fun ⟨c, h, _⟩ => not_neutral i lt le half c h
end

/-- Numbers that are all as far from each other. -/
theorem evenly {e : Fin 13 → S} (u t : K) (p : 0 < t) (h : ∀ k, φ (e k) = u + t * k.1) :
    (∀ a b, φ (e a) < φ (e b) ↔ a < b) ∧ (∀ a b, φ (e a) ≤ φ (e b) ↔ a ≤ b) ∧
      ∀ a b c, φ (e a) + φ (e b) = 2 * φ (e c) ↔ a.1 + b.1 = 2 * c.1 := by
  refine ⟨fun a b => ?_, fun a b => ?_, fun a b c => ?_⟩
  · rw [h, h, add_lt_add_iff_left, mul_lt_mul_iff_right₀ p, Nat.cast_lt]; rfl
  · rw [h, h, add_le_add_iff_left, mul_le_mul_iff_right₀ p, Nat.cast_le]; rfl
  · rw [h, h, h]
    constructor
    · intro m
      have : t * ((a.1 + b.1 : ℕ) : K) = t * ((2 * c.1 : ℕ) : K) := by push_cast; linarith
      exact Nat.cast_injective (mul_left_cancel₀ p.ne' this)
    · intro m
      have : ((a.1 + b.1 : ℕ) : K) = ((2 * c.1 : ℕ) : K) := by rw [m]
      push_cast at this; linear_combination t * this

end Odbas.Median
