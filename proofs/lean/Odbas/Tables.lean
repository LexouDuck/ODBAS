import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Tauto
import Odbas.Basic

/-! Tables of data, as in relational algebra, and what can be done with them.

- A row is a set of cells, and a cell is the name of a column, with a value. There is at most one
  value for each column.
- A table is a finite set of columns, and a finite set of rows which all have these columns. Two
  tables without any row are still different if their columns are.
- Columns are named by numbers, as only the names matter. Values are numbers too, or NULL, which is
  written `none`. NULL is a value like the others here: it is equal to itself, unlike in SQL. -/

namespace Odbas

abbrev Row := Finset (ℕ × Option ℕ)

/-- No column has two values. -/
abbrev Functional (r : Row) : Prop := ∀ p ∈ r, ∀ q ∈ r, p.1 = q.1 → p = q

@[ext] structure Table where
  columns : Finset ℕ
  rows : Finset Row
  valid : ∀ r ∈ rows, Functional r ∧ r.image Prod.fst = columns

namespace Table

instance : DecidableEq Table := fun a b =>
  decidable_of_iff (a.columns = b.columns ∧ a.rows = b.rows) Table.ext_iff.symm

/-- To write a table: the names of the columns, then the values of each row. -/
def table (columns : List ℕ) (rows : List (List ℕ)) : Table where
  columns := columns.toFinset
  rows := ((rows.map fun r => (columns.zip (r.map some)).toFinset).toFinset).filter
    fun r => Functional r ∧ r.image Prod.fst = columns.toFinset
  valid _ h := (Finset.mem_filter.mp h).2

/-- What a row has in some columns. -/
abbrev restrict (X : Finset ℕ) (r : Row) : Row := r.filter (·.1 ∈ X)
/-- Two rows can be put together if they agree on the columns that they share. -/
abbrev Agree (r s : Row) : Prop := Functional (r ∪ s)
/-- Some row of `a` agrees with `r`. -/
abbrev Matches (r : Row) (a : Table) : Prop := ∃ s ∈ a.rows, Agree r s
/-- A row with NULL everywhere. -/
abbrev nulls (X : Finset ℕ) : Row := X.image (·, none)

theorem nulls_columns (X : Finset ℕ) : (nulls X).image Prod.fst = X := by
  simp [nulls, Finset.image_image, Function.comp_def]

/-! ### The operations -/

/-- ⋈ -/
def join (a b : Table) : Table where
  columns := a.columns ∪ b.columns
  rows := ((a.rows ×ˢ b.rows).filter fun p => Agree p.1 p.2).image fun p => p.1 ∪ p.2
  valid r h := by
    obtain ⟨⟨s, t⟩, k, rfl⟩ := Finset.mem_image.mp h
    obtain ⟨m, f⟩ := Finset.mem_filter.mp k
    obtain ⟨hs, ht⟩ := Finset.mem_product.mp m
    exact ⟨f, by rw [Finset.image_union, (a.valid _ hs).2, (b.valid _ ht).2]⟩
/-- ⋉ -/
def semijoin (a b : Table) : Table where
  columns := a.columns
  rows := a.rows.filter (Matches · b)
  valid r h := a.valid r (Finset.mem_filter.mp h).1
/-- ⊳ -/
def antijoin (a b : Table) : Table where
  columns := a.columns
  rows := a.rows.filter (¬ Matches · b)
  valid r h := a.valid r (Finset.mem_filter.mp h).1

theorem agree_nulls {r : Row} {X : Finset ℕ} (h : Functional r) (d : Disjoint (r.image Prod.fst) X) :
    Agree r (nulls X) := by
  have key : ∀ p ∈ r, ∀ q ∈ nulls X, p.1 ≠ q.1 := fun p hp q hq e =>
    Finset.disjoint_left.mp d (Finset.mem_image_of_mem _ hp)
      (e ▸ nulls_columns X ▸ Finset.mem_image_of_mem Prod.fst hq)
  intro p hp q hq e
  rcases Finset.mem_union.mp hp with hp | hp <;> rcases Finset.mem_union.mp hq with hq | hq
  · exact h p hp q hq e
  · exact (key p hp q hq e).elim
  · exact (key q hq p hp e.symm).elim
  · obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hq
    exact congrArg (·, none) e

/-- ⟕ -/
def leftJoin (a b : Table) : Table where
  columns := a.columns ∪ b.columns
  rows := (join a b).rows ∪ (antijoin a b).rows.image (· ∪ nulls (b.columns \ a.columns))
  valid r h := by
    rcases Finset.mem_union.mp h with h | h
    · exact (join a b).valid r h
    obtain ⟨s, k, rfl⟩ := Finset.mem_image.mp h
    have ⟨f, c⟩ := a.valid s (Finset.mem_filter.mp k).1
    refine ⟨agree_nulls f (c ▸ Finset.disjoint_sdiff), ?_⟩
    rw [Finset.image_union, c, nulls_columns, Finset.union_sdiff_self_eq_union]
/-- ⟗ -/
def fullJoin (a b : Table) : Table where
  columns := a.columns ∪ b.columns
  rows := (leftJoin a b).rows ∪ (leftJoin b a).rows
  valid r h := by
    rcases Finset.mem_union.mp h with h | h
    · exact (leftJoin a b).valid r h
    · exact Finset.union_comm a.columns b.columns ▸ (leftJoin b a).valid r h

/-- ∪, ∩ and ∖ need the same columns on both sides. -/
def onRows (f : Finset Row → Finset Row → Finset Row) (sub : ∀ x y, f x y ⊆ x ∪ y) (a b : Table) :
    Option Table :=
  if h : a.columns = b.columns then some {
    columns := a.columns
    rows := f a.rows b.rows
    valid := fun r k => (Finset.mem_union.mp (sub _ _ k)).elim (a.valid r) (h ▸ b.valid r) }
  else none
/-- ∪ -/
def union : Table → Table → Option Table := onRows (· ∪ ·) fun _ _ => subset_rfl
/-- ∩ -/
def inter : Table → Table → Option Table := onRows (· ∩ ·) fun _ _ =>
  Finset.inter_subset_left.trans Finset.subset_union_left
/-- ∖ -/
def diff : Table → Table → Option Table := onRows (· \ ·) fun _ _ =>
  Finset.sdiff_subset.trans Finset.subset_union_left
/-- ×: the two tables cannot share a column. -/
def product (a b : Table) : Option Table :=
  if Disjoint a.columns b.columns then some (join a b) else none

/-- σ_φ -/
def select (φ : Row → Bool) (a : Table) : Table where
  columns := a.columns
  rows := a.rows.filter (φ · = true)
  valid r h := a.valid r (Finset.mem_filter.mp h).1
/-- ⋈_θ: the condition is on the two rows once they are together. -/
def thetaJoin (θ : Row → Bool) (a b : Table) : Option Table := (product a b).map (select θ)

theorem restrict_valid {r : Row} {X Y : Finset ℕ} (h : Functional r ∧ r.image Prod.fst = Y) :
    Functional (restrict X r) ∧ (restrict X r).image Prod.fst = Y ∩ X := by
  refine ⟨fun p hp q hq => h.1 p (Finset.mem_filter.mp hp).1 q (Finset.mem_filter.mp hq).1, ?_⟩
  ext c
  simp only [← h.2, Finset.mem_image, Finset.mem_filter, Finset.mem_inter]
  constructor
  · rintro ⟨p, ⟨hp, hx⟩, rfl⟩; exact ⟨⟨p, hp, rfl⟩, hx⟩
  · rintro ⟨⟨p, hp, rfl⟩, hx⟩; exact ⟨p, ⟨hp, hx⟩, rfl⟩

/-- ÷: the rows of `a`, without the columns of `b`, which are in `a` with every row of `b`. -/
def divide (a b : Table) : Option Table :=
  if b.columns ⊆ a.columns then some {
    columns := a.columns \ b.columns
    rows := (a.rows.image (restrict (a.columns \ b.columns))).filter
      fun r => ∀ s ∈ b.rows, r ∪ s ∈ a.rows
    valid := fun r h => by
      obtain ⟨s, k, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp h).1
      have := restrict_valid (X := a.columns \ b.columns) (a.valid s k)
      rwa [Finset.inter_eq_right.mpr Finset.sdiff_subset] at this }
  else none

/-- π_X, for a table which has all the columns of X. -/
def project (X : Finset ℕ) (a : Table) : Option Table :=
  if h : X ⊆ a.columns then some {
    columns := X
    rows := a.rows.image (restrict X)
    valid := fun r k => by
      obtain ⟨s, m, rfl⟩ := Finset.mem_image.mp k
      have := restrict_valid (X := X) (a.valid s m)
      rwa [Finset.inter_eq_right.mpr h] at this }
  else none

/-- The column x becomes y. -/
abbrev renameCell (x y : ℕ) (p : ℕ × Option ℕ) : ℕ × Option ℕ := if p.1 = x then (y, p.2) else p
/-- ρ_{x→y}, for a table which has the column x, and not y. -/
def rename (x y : ℕ) (a : Table) : Option Table :=
  if h : x ∈ a.columns ∧ y ∉ a.columns then some {
    columns := insert y (a.columns.erase x)
    rows := a.rows.image (·.image (renameCell x y))
    valid := fun r k => by
      obtain ⟨s, m, rfl⟩ := Finset.mem_image.mp k
      obtain ⟨f, c⟩ := a.valid s m
      have not_y : ∀ p ∈ s, p.1 ≠ y := fun p hp e =>
        h.2 (c ▸ Finset.mem_image.mpr ⟨p, hp, e⟩)
      constructor
      · intro _ hp' _ hq' e
        obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hp'
        obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hq'
        have np := not_y p hp
        have nq := not_y q hq
        by_cases px : p.1 = x <;> by_cases qx : q.1 = x <;> simp only [renameCell, px, qx, ite_true, ite_false] at e ⊢
        · rw [f p hp q hq (px.trans qx.symm)]
        · exact (nq e.symm).elim
        · exact (np e).elim
        · exact f p hp q hq e
      · ext z
        simp only [Finset.mem_image, Finset.mem_insert, Finset.mem_erase, ← c]
        constructor
        · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩
          by_cases px : p.1 = x
          · simp [renameCell, px]
          · simp only [renameCell, px, ite_false]; exact .inr ⟨px, p, hp, rfl⟩
        · rintro (rfl | ⟨n, p, hp, rfl⟩)
          · obtain ⟨p, hp, e⟩ := Finset.mem_image.mp (c ▸ h.1)
            exact ⟨_, ⟨p, hp, rfl⟩, by simp [renameCell, e]⟩
          · exact ⟨_, ⟨p, hp, rfl⟩, by simp [renameCell, n]⟩ }
  else none

/-- γ: one row for each group of rows that agree on X, and `g` of this group in the column y. -/
def aggregate (X : Finset ℕ) (y : ℕ) (g : Finset Row → Option ℕ) (a : Table) : Option Table :=
  if h : X ⊆ a.columns then some {
    columns := insert y X
    rows := (a.rows.image (restrict X)).image fun k =>
      restrict (X.erase y) k ∪ {(y, g (a.rows.filter (restrict X · = k)))}
    valid := fun r k => by
      obtain ⟨t, m, rfl⟩ := Finset.mem_image.mp k
      obtain ⟨s, n, rfl⟩ := Finset.mem_image.mp m
      have v := restrict_valid (X := X) (a.valid s n)
      rw [Finset.inter_eq_right.mpr h] at v
      obtain ⟨f, c⟩ := restrict_valid (X := X.erase y) v
      rw [Finset.inter_eq_right.mpr (Finset.erase_subset _ _)] at c
      have not_y : ∀ p ∈ restrict (X.erase y) (restrict X s), p.1 ≠ y := fun p hp e => by
        have : p.1 ∈ X.erase y := c ▸ Finset.mem_image_of_mem _ hp
        exact (Finset.mem_erase.mp this).1 e
      constructor
      · intro p hp q hq e
        rcases Finset.mem_union.mp hp with hp | hp <;> rcases Finset.mem_union.mp hq with hq | hq
        · exact f p hp q hq e
        · rw [Finset.mem_singleton.mp hq] at e; exact (not_y p hp e).elim
        · rw [Finset.mem_singleton.mp hp] at e; exact (not_y q hq e.symm).elim
        · rw [Finset.mem_singleton.mp hp, Finset.mem_singleton.mp hq]
      · rw [Finset.image_union, c, Finset.image_singleton]
        ext z; simp only [Finset.mem_union, Finset.mem_erase, Finset.mem_singleton, Finset.mem_insert]
        tauto }
  else none

end Table
end Odbas
