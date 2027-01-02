import Odbas.PartialOption
import Odbas.Symmetries
import Odbas.TableFacts

/-! The symmetries of the operations on tables: two values can take the place of each other, in all the columns. -/

namespace Odbas.TableSymmetries
open Table

/-- The values 0 and 1 take the place of each other, and the other ones, and NULL, stay. -/
def value : Option ℕ → Option ℕ
  | some 0 => some 1
  | some 1 => some 0
  | x => x
theorem value_value (x : Option ℕ) : value (value x) = x := by
  match x with
  | none | some 0 | some 1 | some (_ + 2) => rfl
def cell (p : ℕ × Option ℕ) : ℕ × Option ℕ := (p.1, value p.2)
theorem cell_cell (p : ℕ × Option ℕ) : cell (cell p) = p := by rw [cell, cell, value_value]
def row (r : Row) : Row := r.image cell
theorem mem_row {p : ℕ × Option ℕ} {r : Row} : p ∈ row r ↔ cell p ∈ r := by
  rw [row, Finset.mem_image]
  exact ⟨fun ⟨q, h, e⟩ => by rw [← e, cell_cell]; exact h, fun h => ⟨_, h, cell_cell p⟩⟩
theorem row_row (r : Row) : row (row r) = r := by ext p; rw [mem_row, mem_row, cell_cell]
theorem row_union (r s : Row) : row (r ∪ s) = row r ∪ row s := Finset.image_union _ _
theorem row_columns (r : Row) : (row r).image Prod.fst = r.image Prod.fst := by rw [row, Finset.image_image]; rfl
theorem functional {r : Row} (h : Functional r) : Functional (row r) := fun p hp q hq e => by
  have := h _ (mem_row.mp hp) _ (mem_row.mp hq) e
  rw [← cell_cell p, this, cell_cell]
theorem agree {r s : Row} : Agree (row r) (row s) ↔ Agree r s := by
  have one {r s : Row} (h : Agree r s) : Agree (row r) (row s) := by
    have := functional h; rwa [row_union] at this
  exact ⟨fun h => by have := one h; rwa [row_row, row_row] at this, one⟩
theorem row_nulls (X : Finset ℕ) : row (nulls X) = nulls X := by rw [row, nulls, Finset.image_image]; rfl
theorem row_restrict (X : Finset ℕ) (r : Row) : row (restrict X r) = restrict X (row r) := by
  ext p; rw [mem_row, Finset.mem_filter, Finset.mem_filter, mem_row]; rfl

/-- The same table, with these values. -/
def turn (a : Table) : Table where
  columns := a.columns
  rows := a.rows.image row
  valid r h := by
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp h
    exact ⟨functional (a.valid s hs).1, (row_columns s).trans (a.valid s hs).2⟩
theorem mem_turn {a : Table} {r : Row} : r ∈ (turn a).rows ↔ row r ∈ a.rows := by
  show r ∈ a.rows.image row ↔ _
  rw [Finset.mem_image]
  exact ⟨fun ⟨q, h, e⟩ => by rw [← e, row_row]; exact h, fun h => ⟨_, h, row_row r⟩⟩
theorem same {a b : Table} (c : a.columns = b.columns) (h : ∀ r, r ∈ a.rows ↔ r ∈ b.rows) : a = b := Table.ext c (Finset.ext h)
theorem turn_turn (a : Table) : turn (turn a) = a := same rfl fun r => by rw [mem_turn, mem_turn, row_row]
theorem turn_ne : turn (table [0] [[0]]) ≠ table [0] [[0]] := by decide

theorem matches_turn {r : Row} {b : Table} : Matches r (turn b) ↔ Matches (row r) b := by
  constructor
  · rintro ⟨s, h, k⟩; exact ⟨row s, mem_turn.mp h, agree.mpr k⟩
  · rintro ⟨s, h, k⟩; exact ⟨row s, mem_turn.mpr (by rwa [row_row]), by rw [← agree, row_row]; exact k⟩
theorem turn_semijoin (a b : Table) : turn (semijoin a b) = semijoin (turn a) (turn b) := same rfl fun r => by
  rw [mem_turn, mem_semijoin, mem_semijoin, mem_turn, matches_turn]
theorem turn_antijoin (a b : Table) : turn (antijoin a b) = antijoin (turn a) (turn b) := same rfl fun r => by
  rw [mem_turn, mem_antijoin, mem_antijoin, mem_turn, matches_turn]
theorem turn_join (a b : Table) : turn (join a b) = join (turn a) (turn b) := same rfl fun u => by
  rw [mem_turn, mem_join, mem_join]
  constructor
  · rintro ⟨r, hr, s, hs, h, e⟩
    exact ⟨row r, mem_turn.mpr (by rwa [row_row]), row s, mem_turn.mpr (by rwa [row_row]), agree.mpr h, by rw [← row_union, e, row_row]⟩
  · rintro ⟨r, hr, s, hs, h, e⟩
    exact ⟨row r, mem_turn.mp hr, row s, mem_turn.mp hs, agree.mpr h, by rw [← row_union, e]⟩
theorem turn_leftJoin (a b : Table) : turn (leftJoin a b) = leftJoin (turn a) (turn b) := same rfl fun u => by
  have j : row u ∈ (join a b).rows ↔ u ∈ (join (turn a) (turn b)).rows := by rw [← turn_join, mem_turn]
  rw [mem_turn]
  show row u ∈ (join a b).rows ∪ (antijoin a b).rows.image (· ∪ nulls (b.columns \ a.columns)) ↔
    u ∈ (join (turn a) (turn b)).rows ∪ (antijoin (turn a) (turn b)).rows.image (· ∪ nulls (b.columns \ a.columns))
  rw [Finset.mem_union, Finset.mem_union, j]
  refine or_congr_right ?_
  rw [← turn_antijoin, Finset.mem_image, Finset.mem_image]
  constructor
  · rintro ⟨s, h, e⟩; exact ⟨row s, mem_turn.mpr (by rwa [row_row]), by rw [← row_nulls, ← row_union, e, row_row]⟩
  · rintro ⟨s, h, e⟩; exact ⟨row s, mem_turn.mp h, by rw [← row_nulls, ← row_union, e]⟩
theorem turn_fullJoin (a b : Table) : turn (fullJoin a b) = fullJoin (turn a) (turn b) := same rfl fun u => by
  rw [mem_turn]
  show row u ∈ (leftJoin a b).rows ∪ (leftJoin b a).rows ↔ u ∈ (leftJoin (turn a) (turn b)).rows ∪ (leftJoin (turn b) (turn a)).rows
  rw [Finset.mem_union, Finset.mem_union, ← turn_leftJoin, ← turn_leftJoin, mem_turn, mem_turn]
theorem total {op : Table → Table → Table} (h : ∀ a b, turn (op a b) = op (turn a) (turn b)) : ¬ Binary.Rigid op :=
  Symmetries.not_rigid turn turn_turn h turn_ne
theorem part {op : Table → Table → Option Table} (h : ∀ a b, (op a b).map turn = op (turn a) (turn b)) : ¬ Partial.Rigid (Partial.results op) :=
  Symmetries.not_rigid_part turn turn_turn (fun a b v e => by
    have e : op a b = some v := e
    show op (turn a) (turn b) = some (turn v)
    rw [← h, e]; rfl) turn_ne
theorem turn_onRows {f : Finset Row → Finset Row → Finset Row} {sub : ∀ x y, f x y ⊆ x ∪ y} (p : Prop → Prop → Prop)
    (h : ∀ x y r, r ∈ f x y ↔ p (r ∈ x) (r ∈ y)) (a b : Table) : (onRows f sub a b).map turn = onRows f sub (turn a) (turn b) := by
  unfold onRows
  by_cases c : a.columns = b.columns
  · rw [dif_pos c, dif_pos (show (turn a).columns = (turn b).columns from c)]
    refine congrArg some (same rfl fun r => ?_)
    rw [mem_turn]
    show row r ∈ f _ _ ↔ r ∈ f _ _
    rw [h, h, mem_turn, mem_turn]
  · rw [dif_neg c, dif_neg (show ¬ (turn a).columns = (turn b).columns from c)]; rfl
theorem turn_product (a b : Table) : (product a b).map turn = product (turn a) (turn b) := by
  unfold product
  by_cases c : Disjoint a.columns b.columns
  · rw [if_pos c, if_pos (show Disjoint (turn a).columns (turn b).columns from c)]; exact congrArg some (turn_join a b)
  · rw [if_neg c, if_neg (show ¬ Disjoint (turn a).columns (turn b).columns from c)]; rfl
theorem turn_theta (a b : Table) : (thetaJoin (fun _ => true) a b).map turn = thetaJoin (fun _ => true) (turn a) (turn b) := by
  have all (x : Table) : select (fun _ => true) x = x := same rfl fun r => by simp [select]
  have t (a b : Table) : thetaJoin (fun _ => true) a b = product a b := by
    rw [thetaJoin, show select (fun _ => true) = id from funext all, Option.map_id]; rfl
  rw [t, t, turn_product]
theorem turn_divide (a b : Table) : (divide a b).map turn = divide (turn a) (turn b) := by
  unfold divide
  by_cases c : b.columns ⊆ a.columns
  · rw [if_pos c, if_pos (show (turn b).columns ⊆ (turn a).columns from c)]
    refine congrArg some (same rfl fun r => ?_)
    rw [mem_turn]
    show row r ∈ Finset.filter _ _ ↔ r ∈ Finset.filter _ _
    rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_image, Finset.mem_image]
    refine and_congr ?_ ?_
    · constructor
      · rintro ⟨s, h, e⟩; exact ⟨row s, mem_turn.mpr (by rwa [row_row]), by
          show restrict (a.columns \ b.columns) (row s) = r; rw [← row_restrict, e, row_row]⟩
      · rintro ⟨s, h, e⟩; exact ⟨row s, mem_turn.mp h, by rw [← row_restrict]; exact congrArg row e⟩
    · constructor
      · intro h s hs; rw [mem_turn, row_union]; exact h _ (mem_turn.mp hs)
      · intro h s hs; have := h (row s) (mem_turn.mpr (by rwa [row_row])); rwa [mem_turn, row_union, row_row] at this
  · rw [if_neg c, if_neg (show ¬ (turn b).columns ⊆ (turn a).columns from c)]; rfl

end Odbas.TableSymmetries
