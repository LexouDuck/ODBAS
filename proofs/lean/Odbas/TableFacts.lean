import Odbas.Binary
import Odbas.Tables

/-! What the proofs about tables share. -/

namespace Odbas.Table
open Finset

/-- No column, and one row: the neutral element of ⋈ and ×. -/
abbrev unit : Table := table [] [[]]
/-- No row. -/
def blank (X : Finset ℕ) : Table := ⟨X, ∅, by simp⟩

/-! ### Rows that agree -/

theorem subset_of_agree {t r : Row} (h : Agree t r) (c : r.image Prod.fst ⊆ t.image Prod.fst) :
    r ⊆ t := fun p hp => by
  obtain ⟨q, hq, e⟩ := mem_image.mp (c (mem_image_of_mem _ hp))
  exact h q (mem_union_left _ hq) p (mem_union_right _ hp) e ▸ hq
theorem agree_of_subset {t r : Row} (h : Functional t) (s : r ⊆ t) : Agree t r := by
  rwa [Agree, union_eq_left.mpr s]
theorem agree_comm {r s : Row} : Agree r s ↔ Agree s r := by rw [Agree, Agree, union_comm]
theorem agree_mono {r s r' s' : Row} (h : Agree r s) (hr : r' ⊆ r) (hs : s' ⊆ s) : Agree r' s' :=
  fun p hp q hq => h p (union_subset_union hr hs hp) q (union_subset_union hr hs hq)
/-- Two rows of a table never agree, unless they are the same. -/
theorem eq_of_agree {a : Table} {r s : Row} (hr : r ∈ a.rows) (hs : s ∈ a.rows) (h : Agree r s) :
    r = s :=
  have c := (a.valid r hr).2.trans (a.valid s hs).2.symm
  (subset_of_agree (agree_comm.mp h) c.le).antisymm (subset_of_agree h c.ge)
theorem agree_self {a : Table} {r : Row} (h : r ∈ a.rows) : Agree r r := by
  rw [Agree, union_self]; exact (a.valid r h).1
theorem matches_self {a : Table} {r : Row} (h : r ∈ a.rows) : Matches r a := ⟨r, h, agree_self h⟩

/-! ### ⋈ -/

theorem mem_join {a b : Table} {u : Row} :
    u ∈ (join a b).rows ↔ ∃ r ∈ a.rows, ∃ s ∈ b.rows, Agree r s ∧ r ∪ s = u := by
  simp only [join, mem_image, mem_filter, mem_product, Prod.exists]
  constructor
  · rintro ⟨r, s, ⟨⟨hr, hs⟩, h⟩, e⟩; exact ⟨r, hr, s, hs, h, e⟩
  · rintro ⟨r, hr, s, hs, h, e⟩; exact ⟨r, s, ⟨⟨hr, hs⟩, h⟩, e⟩
theorem join_comm (a b : Table) : join a b = join b a := by
  refine Table.ext (union_comm _ _) (Finset.ext fun u => ?_)
  simp only [mem_join]
  constructor <;> rintro ⟨r, hr, s, hs, h, e⟩ <;>
    exact ⟨s, hs, r, hr, agree_comm.mp h, (union_comm _ _).trans e⟩
theorem join_assoc (a b c : Table) : join (join a b) c = join a (join b c) := by
  refine Table.ext (union_assoc _ _ _) (Finset.ext fun u => ?_)
  constructor
  · intro hu
    obtain ⟨_, h1, t, ht, h, rfl⟩ := mem_join.mp hu
    obtain ⟨r, hr, s, hs, _, rfl⟩ := mem_join.mp h1
    have all : Functional (r ∪ (s ∪ t)) := union_assoc r s t ▸ h
    exact mem_join.mpr ⟨r, hr, s ∪ t, mem_join.mpr ⟨s, hs, t, ht,
      agree_mono h subset_union_right subset_rfl, rfl⟩, all, (union_assoc _ _ _).symm⟩
  · intro hu
    obtain ⟨r, hr, _, h1, h, rfl⟩ := mem_join.mp hu
    obtain ⟨s, hs, t, ht, _, rfl⟩ := mem_join.mp h1
    have all : Functional (r ∪ s ∪ t) := (union_assoc r s t).symm ▸ h
    exact mem_join.mpr ⟨r ∪ s, mem_join.mpr ⟨r, hr, s, hs,
      agree_mono h subset_rfl subset_union_left, rfl⟩, t, ht, all, union_assoc _ _ _⟩
theorem join_self (a : Table) : join a a = a := by
  refine Table.ext (union_self _) (Finset.ext fun u => ?_)
  rw [mem_join]
  constructor
  · rintro ⟨r, hr, s, hs, h, rfl⟩; rwa [eq_of_agree hr hs h, union_self]
  · exact fun h => ⟨u, h, u, h, agree_self h, union_self u⟩
theorem mem_unit {r : Row} : r ∈ unit.rows ↔ r = ∅ := by
  rw [show unit.rows = {∅} by decide, mem_singleton]
theorem join_unit (a : Table) : join a unit = a := by
  refine Table.ext (union_empty _) (Finset.ext fun u => ?_)
  rw [mem_join]
  constructor
  · rintro ⟨r, hr, s, hs, h, rfl⟩; rwa [mem_unit.mp hs, union_empty]
  · exact fun h => ⟨u, h, ∅, mem_unit.mpr rfl, by rw [Agree, union_empty]; exact (a.valid u h).1,
      union_empty u⟩

/-! ### ⋉ and ⊳ -/

theorem mem_semijoin {a b : Table} {r : Row} :
    r ∈ (semijoin a b).rows ↔ r ∈ a.rows ∧ Matches r b := mem_filter
theorem mem_antijoin {a b : Table} {r : Row} :
    r ∈ (antijoin a b).rows ↔ r ∈ a.rows ∧ ¬ Matches r b := mem_filter
theorem semijoin_self (a : Table) : semijoin a a = a :=
  Table.ext rfl (filter_true_of_mem fun _ => matches_self)
theorem semijoin_twice (a b : Table) : semijoin (semijoin a b) b = semijoin a b :=
  Table.ext rfl (filter_true_of_mem fun _ h => (mem_semijoin.mp h).2)
/-- What is left of `a` still matches `a`. -/
theorem semijoin_back (a b : Table) : semijoin (semijoin a b) a = semijoin a b :=
  Table.ext rfl (filter_true_of_mem fun _ h => matches_self (mem_semijoin.mp h).1)
theorem semijoin_semijoin (a b : Table) : semijoin a (semijoin b a) = semijoin a b := by
  refine Table.ext rfl (filter_congr fun r hr => ⟨?_, ?_⟩)
  · rintro ⟨s, hs, h⟩; exact ⟨s, (mem_semijoin.mp hs).1, h⟩
  · rintro ⟨s, hs, h⟩; exact ⟨s, mem_semijoin.mpr ⟨hs, r, hr, agree_comm.mp h⟩, h⟩
theorem semijoin_same (a b : Table) : semijoin a (semijoin a b) = semijoin a b := by
  refine Table.ext rfl (filter_congr fun r hr => ⟨?_, ?_⟩)
  · rintro ⟨s, hs, h⟩
    obtain ⟨hs, m⟩ := mem_semijoin.mp hs
    exact eq_of_agree hr hs h ▸ m
  · exact fun m => ⟨r, mem_semijoin.mpr ⟨hr, m⟩, agree_self hr⟩
theorem matches_unit {a : Table} {r : Row} (h : r ∈ a.rows) : Matches r unit :=
  ⟨∅, mem_unit.mpr rfl, by rw [Agree, union_empty]; exact (a.valid r h).1⟩
theorem semijoin_unit (a : Table) : semijoin a unit = a :=
  Table.ext rfl (filter_true_of_mem fun _ => matches_unit)
theorem antijoin_blank (a : Table) (X : Finset ℕ) : antijoin a (blank X) = a :=
  Table.ext rfl (filter_true_of_mem fun _ _ ⟨_, h, _⟩ => notMem_empty _ h)
theorem antijoin_self (a : Table) : antijoin a a = blank a.columns :=
  Table.ext rfl (filter_false_of_mem fun _ h => not_not.mpr (matches_self h))
theorem semijoin_blank (a : Table) (X : Finset ℕ) : semijoin (blank X) a = blank X :=
  Table.ext rfl (filter_empty _)
theorem blank_antijoin (a : Table) (X : Finset ℕ) : antijoin (blank X) a = blank X :=
  Table.ext rfl (filter_empty _)

/-! ### ⟕ and ⟗ -/

theorem mem_leftJoin {a b : Table} {u : Row} : u ∈ (leftJoin a b).rows ↔
    (∃ r ∈ a.rows, ∃ s ∈ b.rows, Agree r s ∧ r ∪ s = u) ∨
      ∃ r ∈ a.rows, ¬ Matches r b ∧ r ∪ nulls (b.columns \ a.columns) = u := by
  simp only [leftJoin, mem_union, mem_join, mem_image, mem_antijoin, and_assoc]
/-- When `a` has no other column than those of `x`, it adds nothing to it. -/
theorem leftJoin_absorb {x a : Table} (h : a.columns ⊆ x.columns) : leftJoin x a = x := by
  have none : nulls (a.columns \ x.columns) = ∅ := by rw [sdiff_eq_empty_iff_subset.mpr h]; rfl
  refine Table.ext (union_eq_left.mpr h) (Finset.ext fun t => ?_)
  rw [mem_leftJoin, none]
  constructor
  · rintro (⟨t, ht, r, hr, g, rfl⟩ | ⟨t, ht, _, rfl⟩)
    · rwa [union_eq_left.mpr (subset_of_agree g ((a.valid r hr).2 ▸ (x.valid t ht).2 ▸ h))]
    · rwa [union_empty]
  · intro ht
    by_cases m : Matches t a
    · obtain ⟨r, hr, g⟩ := m
      exact .inl ⟨t, ht, r, hr, g,
        union_eq_left.mpr (subset_of_agree g ((a.valid r hr).2 ▸ (x.valid t ht).2 ▸ h))⟩
    · exact .inr ⟨t, ht, m, union_empty t⟩
theorem leftJoin_self (a : Table) : leftJoin a a = a := leftJoin_absorb subset_rfl
theorem leftJoin_back (a b : Table) : leftJoin (leftJoin a b) a = leftJoin a b :=
  leftJoin_absorb subset_union_left
theorem leftJoin_twice (a b : Table) : leftJoin (leftJoin a b) b = leftJoin a b :=
  leftJoin_absorb subset_union_right
theorem subset_leftJoin {a b : Table} {u : Row} (h : u ∈ (leftJoin a b).rows) :
    ∃ r ∈ a.rows, r ⊆ u := by
  rcases mem_leftJoin.mp h with ⟨r, hr, s, _, _, rfl⟩ | ⟨r, hr, _, rfl⟩ <;>
    exact ⟨r, hr, subset_union_left⟩
/-- Each row of `a` has its place in `a ⟕ b`. -/
theorem in_leftJoin {a : Table} (b : Table) {r : Row} (h : r ∈ a.rows) :
    ∃ u ∈ (leftJoin a b).rows, r ⊆ u := by
  by_cases m : Matches r b
  · obtain ⟨s, hs, g⟩ := m
    exact ⟨_, mem_leftJoin.mpr (.inl ⟨r, h, s, hs, g, rfl⟩), subset_union_left⟩
  · exact ⟨_, mem_leftJoin.mpr (.inr ⟨r, h, m, rfl⟩), subset_union_left⟩
/-- When each row of `z` has a row of `a` in it, and each row of `a` is in one, `a ⟕ z` is `z`. -/
theorem leftJoin_above {a z : Table} (c : a.columns ⊆ z.columns)
    (h1 : ∀ u ∈ z.rows, ∃ r ∈ a.rows, r ⊆ u) (h2 : ∀ r ∈ a.rows, ∃ u ∈ z.rows, r ⊆ u) :
    leftJoin a z = z := by
  refine Table.ext (union_eq_right.mpr c) (Finset.ext fun u => ?_)
  have fits {r u : Row} (hu : u ∈ z.rows) (s : r ⊆ u) : Agree r u :=
    agree_comm.mp (agree_of_subset (z.valid u hu).1 s)
  rw [mem_leftJoin]
  constructor
  · rintro (⟨r, hr, u, hu, g, rfl⟩ | ⟨r, hr, m, _⟩)
    · have := subset_of_agree (agree_comm.mp g) ((a.valid r hr).2 ▸ (z.valid u hu).2 ▸ c)
      rwa [union_eq_right.mpr this]
    · obtain ⟨u, hu, s⟩ := h2 r hr
      exact (m ⟨u, hu, fits hu s⟩).elim
  · intro hu
    obtain ⟨r, hr, s⟩ := h1 u hu
    exact .inl ⟨r, hr, u, hu, fits hu s, union_eq_right.mpr s⟩
theorem leftJoin_same (a b : Table) : leftJoin a (leftJoin a b) = leftJoin a b :=
  leftJoin_above subset_union_left (fun _ => subset_leftJoin) fun _ => in_leftJoin b
theorem leftJoin_leftJoin (a b : Table) : leftJoin a (leftJoin b a) = leftJoin a b := by
  have col : (b.columns ∪ a.columns) \ a.columns = b.columns \ a.columns := union_sdiff_right _ _
  have matched (r : Row) (hr : r ∈ a.rows) : Matches r (leftJoin b a) ↔ Matches r b := by
    constructor
    · rintro ⟨u, hu, g⟩
      obtain ⟨s, hs, k⟩ := subset_leftJoin hu
      exact ⟨s, hs, agree_mono g subset_rfl k⟩
    · rintro ⟨s, hs, g⟩
      refine ⟨s ∪ r, mem_leftJoin.mpr (.inl ⟨s, hs, r, hr, agree_comm.mp g, rfl⟩), ?_⟩
      rw [Agree, union_left_comm, union_self]; exact agree_comm.mp g
  refine Table.ext ?_ (Finset.ext fun u => ?_)
  · show a.columns ∪ (b.columns ∪ a.columns) = a.columns ∪ b.columns
    rw [union_left_comm, union_self, union_comm]
  rw [mem_leftJoin, mem_leftJoin]
  refine or_congr ⟨?_, ?_⟩ (exists_congr fun r => and_congr_right fun hr => ?_)
  · rintro ⟨r, hr, t, ht, g, rfl⟩
    rcases mem_leftJoin.mp ht with ⟨s, hs, r', hr', k, rfl⟩ | ⟨s, hs, m, rfl⟩
    · obtain rfl := eq_of_agree hr hr' (agree_mono g subset_rfl subset_union_right)
      exact ⟨r, hr, s, hs, agree_comm.mp k, by rw [union_left_comm, union_self, union_comm]⟩
    · exact (m ⟨r, hr, agree_comm.mp (agree_mono g subset_rfl subset_union_left)⟩).elim
  · rintro ⟨r, hr, s, hs, g, rfl⟩
    have e : r ∪ (s ∪ r) = r ∪ s := by rw [union_left_comm, union_self, union_comm]
    exact ⟨r, hr, s ∪ r, mem_leftJoin.mpr (.inl ⟨s, hs, r, hr, agree_comm.mp g, rfl⟩),
      by rw [Agree, e]; exact g, e⟩
  · rw [matched r hr]; show _ ∧ r ∪ nulls ((b.columns ∪ a.columns) \ a.columns) = u ↔ _
    rw [col]

theorem mem_fullJoin {a b : Table} {u : Row} :
    u ∈ (fullJoin a b).rows ↔ u ∈ (leftJoin a b).rows ∨ u ∈ (leftJoin b a).rows := mem_union
theorem fullJoin_comm (a b : Table) : fullJoin a b = fullJoin b a :=
  Table.ext (union_comm _ _) (union_comm _ _)
theorem fullJoin_self (a : Table) : fullJoin a a = a :=
  Table.ext (union_self _) (Finset.ext fun u => by rw [mem_fullJoin, leftJoin_self, or_self])
theorem fullJoin_same (a b : Table) : fullJoin a (fullJoin a b) = fullJoin a b := by
  have c : a.columns ⊆ (fullJoin a b).columns := subset_union_left
  refine Table.ext (union_eq_right.mpr c) (Finset.ext fun u => ?_)
  rw [mem_fullJoin, leftJoin_absorb c]
  refine or_iff_right_of_imp fun h => ?_
  rcases mem_leftJoin.mp h with ⟨r, hr, u, hu, g, rfl⟩ | ⟨r, hr, m, _⟩
  · have := subset_of_agree (agree_comm.mp g)
      ((a.valid r hr).2 ▸ ((fullJoin a b).valid u hu).2 ▸ c)
    rwa [union_eq_right.mpr this]
  · obtain ⟨u, hu, s⟩ := in_leftJoin b hr
    have hu := mem_fullJoin.mpr (.inl hu)
    exact (m ⟨u, hu, agree_comm.mp (agree_of_subset ((fullJoin a b).valid u hu).1 s)⟩).elim
theorem fullJoin_blank (a : Table) : fullJoin a (blank ∅) = a := by
  refine Table.ext (union_empty _) (Finset.ext fun u => ?_)
  rw [mem_fullJoin, leftJoin_absorb (empty_subset _), mem_leftJoin]
  simp [blank]

/-! ### Which columns there are -/

/-- There is always a column which is not in a table. -/
theorem fresh (X : Finset ℕ) : ∃ c, ¬ {c} ⊆ X :=
  (Infinite.exists_notMem_finset X).imp fun _ h k => h (singleton_subset_iff.mp k)

section
open Binary
variable {op : Table → Table → Table}

/-- When the columns of `a` are all in `a ○ b`. -/
theorem not_weaklyInversible_of_left (h : ∀ a b, a.columns ⊆ (op a b).columns) :
    ¬ WeaklyInversible op := fun ⟨e, _, i⟩ => by
  obtain ⟨c, hc⟩ := fresh e.columns
  obtain ⟨b, hb, _⟩ := i (blank {c})
  exact hc (hb ▸ h (blank {c}) b)
theorem not_rightAbsorbant_of_left (h : ∀ a b, a.columns ⊆ (op a b).columns) :
    ¬ RightAbsorbant op := fun ⟨e, i⟩ => by
  obtain ⟨c, hc⟩ := fresh e.columns
  exact hc ((h (blank {c}) e).trans (congrArg columns (i (blank {c}))).le)
theorem not_rightDivisible_of_left (h : ∀ a b, a.columns ⊆ (op a b).columns) :
    ¬ RightDivisible op := fun i => by
  obtain ⟨y, hy, _⟩ := i (blank {0}) (blank ∅)
  exact absurd ((h (blank {0}) y).trans (congrArg columns hy).le) (by decide)
/-- When those of `b` are. -/
theorem not_weaklyInversible_of_right (h : ∀ a b, b.columns ⊆ (op a b).columns) :
    ¬ WeaklyInversible op := fun ⟨e, _, i⟩ => by
  obtain ⟨c, hc⟩ := fresh e.columns
  obtain ⟨b, _, hb⟩ := i (blank {c})
  exact hc (hb ▸ h b (blank {c}))
theorem not_leftAbsorbant_of_right (h : ∀ a b, b.columns ⊆ (op a b).columns) :
    ¬ LeftAbsorbant op := fun ⟨e, i⟩ => by
  obtain ⟨c, hc⟩ := fresh e.columns
  exact hc ((h e (blank {c})).trans (congrArg columns (i (blank {c}))).le)
theorem not_leftDivisible_of_right (h : ∀ a b, b.columns ⊆ (op a b).columns) :
    ¬ LeftDivisible op := fun i => by
  obtain ⟨y, hy, _⟩ := i (blank {0}) (blank ∅)
  exact absurd ((h y (blank {0})).trans (congrArg columns hy).le) (by decide)

end

/-- The only table that changes nothing on the right of ⋉ is `unit`: another one with a row has
some column, and there are values that it does not have in it. -/
theorem semijoin_neutral {e : Table} (h : ∀ a, semijoin a e = a) : e = unit := by
  have row : ∀ a : Table, ∀ r ∈ a.rows, Matches r e := fun a r hr =>
    (mem_semijoin.mp ((h a).symm ▸ hr)).2
  have col : e.columns = ∅ := by
    by_contra n
    obtain ⟨c, hc⟩ := nonempty_of_ne_empty n
    obtain ⟨v, hv⟩ := Infinite.exists_notMem_finset (e.rows.biUnion fun r => r.image Prod.snd)
    obtain ⟨s, hs, g⟩ := row ⟨{c}, {{(c, v)}}, by simp⟩ {(c, v)} (mem_singleton_self _)
    obtain ⟨q, hq, rfl⟩ := mem_image.mp ((e.valid s hs).2 ▸ hc)
    have := g _ (mem_union_left _ (mem_singleton_self _)) q (mem_union_right _ hq) rfl
    exact hv (mem_biUnion.mpr ⟨s, hs, mem_image.mpr ⟨q, hq, by rw [← this]⟩⟩)
  obtain ⟨s, hs, _⟩ := row unit ∅ (mem_unit.mpr rfl)
  have nil : ∀ r ∈ e.rows, r = ∅ := fun r hr => image_eq_empty.mp ((e.valid r hr).2.trans col)
  exact Table.ext col (Finset.ext fun r => by
    rw [mem_unit]; exact ⟨nil r, fun k => k ▸ nil s hs ▸ hs⟩)

end Odbas.Table
