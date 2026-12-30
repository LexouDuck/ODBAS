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

/-! ### The operations

That their rows do have the right columns is proved apart. They are only for proofs, not to be run. -/

noncomputable section

theorem on_image {α : Type} {f : α → Row} {s : Finset α} {X : Finset ℕ}
    (h : ∀ a ∈ s, Functional (f a) ∧ (f a).image Prod.fst = X) :
    ∀ r ∈ s.image f, Functional r ∧ r.image Prod.fst = X := fun _ k => by
  obtain ⟨a, m, rfl⟩ := Finset.mem_image.mp k; exact h a m


theorem join_valid (a b : Table) (p : Row × Row)
    (h : p ∈ (a.rows ×ˢ b.rows).filter fun p => Agree p.1 p.2) :
    Functional (p.1 ∪ p.2) ∧ (p.1 ∪ p.2).image Prod.fst = a.columns ∪ b.columns := by
  obtain ⟨m, f⟩ := Finset.mem_filter.mp h
  obtain ⟨hs, ht⟩ := Finset.mem_product.mp m
  exact ⟨f, by rw [Finset.image_union, (a.valid _ hs).2, (b.valid _ ht).2]⟩
/-- ⋈ -/
def join (a b : Table) : Table where
  columns := a.columns ∪ b.columns
  rows := ((a.rows ×ˢ b.rows).filter fun p => Agree p.1 p.2).image fun p => p.1 ∪ p.2
  valid := on_image (join_valid a b)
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

theorem with_nulls_valid (a b : Table) (s : Row) (h : s ∈ (antijoin a b).rows) :
    Functional (s ∪ nulls (b.columns \ a.columns)) ∧
      (s ∪ nulls (b.columns \ a.columns)).image Prod.fst = a.columns ∪ b.columns := by
  have ⟨f, c⟩ := a.valid s (Finset.mem_filter.mp h).1
  refine ⟨agree_nulls f (c ▸ Finset.disjoint_sdiff), ?_⟩
  rw [Finset.image_union, c, nulls_columns, Finset.union_sdiff_self_eq_union]
/-- ⟕ -/
def leftJoin (a b : Table) : Table where
  columns := a.columns ∪ b.columns
  rows := (join a b).rows ∪ (antijoin a b).rows.image (· ∪ nulls (b.columns \ a.columns))
  valid r h := (Finset.mem_union.mp h).elim ((join a b).valid r ·)
    (on_image (with_nulls_valid a b) r)
/-- ⟗ -/
def fullJoin (a b : Table) : Table where
  columns := a.columns ∪ b.columns
  rows := (leftJoin a b).rows ∪ (leftJoin b a).rows
  valid r h := (Finset.mem_union.mp h).elim ((leftJoin a b).valid r ·)
    (Finset.union_comm b.columns a.columns ▸ (leftJoin b a).valid r ·)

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

theorem project_valid {X : Finset ℕ} {a : Table} (h : X ⊆ a.columns) (s : Row) (m : s ∈ a.rows) :
    Functional (restrict X s) ∧ (restrict X s).image Prod.fst = X := by
  have := restrict_valid (X := X) (a.valid s m)
  rwa [Finset.inter_eq_right.mpr h] at this

/-- ÷: the rows of `a`, without the columns of `b`, which are in `a` with every row of `b`. -/
def divide (a b : Table) : Option Table :=
  if b.columns ⊆ a.columns then some {
    columns := a.columns \ b.columns
    rows := (a.rows.image (restrict (a.columns \ b.columns))).filter
      fun r => ∀ s ∈ b.rows, r ∪ s ∈ a.rows
    valid := fun r h =>
      on_image (project_valid Finset.sdiff_subset) r (Finset.mem_filter.mp h).1 }
  else none

/-- π_X, for a table which has all the columns of X. -/
def project (X : Finset ℕ) (a : Table) : Option Table :=
  if h : X ⊆ a.columns then some {
    columns := X
    rows := a.rows.image (restrict X)
    valid := on_image (project_valid h) }
  else none

/-- The column x becomes y. -/
abbrev renameCell (x y : ℕ) (p : ℕ × Option ℕ) : ℕ × Option ℕ := if p.1 = x then (y, p.2) else p
theorem rename_valid {x y : ℕ} {a : Table} (h : x ∈ a.columns ∧ y ∉ a.columns) (s : Row)
    (m : s ∈ a.rows) : Functional (s.image (renameCell x y)) ∧
      (s.image (renameCell x y)).image Prod.fst = insert y (a.columns.erase x) := by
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
      · exact ⟨_, ⟨p, hp, rfl⟩, by simp [renameCell, n]⟩
/-- ρ_{x→y}, for a table which has the column x, and not y. -/
def rename (x y : ℕ) (a : Table) : Option Table :=
  if h : x ∈ a.columns ∧ y ∉ a.columns then some {
    columns := insert y (a.columns.erase x)
    rows := a.rows.image (·.image (renameCell x y))
    valid := on_image (rename_valid h) }
  else none

theorem aggregate_valid {X : Finset ℕ} {a : Table} (h : X ⊆ a.columns) (y : ℕ) (g : Row → Option ℕ)
    (t : Row) (m : t ∈ a.rows.image (restrict X)) :
    Functional (restrict (X.erase y) t ∪ {(y, g t)}) ∧
      (restrict (X.erase y) t ∪ {(y, g t)}).image Prod.fst = insert y X := by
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
    tauto
/-- γ: one row for each group of rows that agree on X, and `g` of this group in the column y. -/
def aggregate (X : Finset ℕ) (y : ℕ) (g : Finset Row → Option ℕ) (a : Table) : Option Table :=
  if h : X ⊆ a.columns then some {
    columns := insert y X
    rows := (a.rows.image (restrict X)).image fun k =>
      restrict (X.erase y) k ∪ {(y, g (a.rows.filter (restrict X · = k)))}
    valid := on_image (aggregate_valid h y _) }
  else none

end

end Table
end Odbas
