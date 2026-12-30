import Odbas.PartialOption
import Odbas.PartialUnary
import Odbas.TableFacts

/-! What the proofs share about the operations on tables that are not defined everywhere: ∪, ∩ and ∖
are for tables that have the same columns, × for tables that share none, and so on. -/

namespace Odbas.Table
open Finset Partial

/-! ### When both operands must have the same columns

No table has the same columns as all others, so nothing can be neutral or absorbant. -/

section
variable {f : Table → Table → Option Table}
  (same : ∀ a b c, f a b = some c → a.columns = b.columns ∧ c.columns = a.columns)
include same

theorem not_right (e : Table) {v : Table → Table} : ¬ ∀ a, f a e = some (v a) := fun h => by
  obtain ⟨c, hc⟩ := fresh e.columns
  exact hc (same _ _ _ (h (blank {c}))).1.le
theorem not_left (e : Table) {v : Table → Table} : ¬ ∀ a, f e a = some (v a) := fun h => by
  obtain ⟨c, hc⟩ := fresh e.columns
  exact hc (same _ _ _ (h (blank {c}))).1.ge
theorem same_not_closed : ¬ Closed (results f) := fun h => by
  obtain ⟨c, hc⟩ := h (blank ∅) (blank {0})
  exact absurd (same _ _ _ hc).1 (by decide)
theorem same_no_neutral (e : Table) : ¬ Neutral (results f) e := fun h =>
  not_left same e fun a => (h a).2
theorem same_not_leftUnital : ¬ LeftUnital (results f) := fun ⟨e, h, _⟩ => not_left same e h
theorem same_not_rightUnital : ¬ RightUnital (results f) := fun ⟨e, h, _⟩ => not_right same e h
theorem same_not_weaklyInversible : ¬ WeaklyInversible (results f) := fun ⟨e, h, _⟩ =>
  h.elim (not_left same e) (not_right same e)
theorem same_not_absorbant : ¬ Absorbant (results f) := fun ⟨e, h⟩ =>
  not_right same e (v := fun _ => e) fun a => (h a).1
theorem same_not_leftAbsorbant : ¬ LeftAbsorbant (results f) := fun ⟨e, h⟩ => not_left same e h
theorem same_not_rightAbsorbant : ¬ RightAbsorbant (results f) := fun ⟨e, h⟩ =>
  not_right same e h
theorem same_not_leftDivisible : ¬ LeftDivisible (results f) := fun h => by
  obtain ⟨x, hx, _⟩ := h (blank ∅) (blank {0})
  obtain ⟨p, q⟩ := same _ _ _ hx
  exact absurd (q.trans p) (by decide)
theorem same_not_rightDivisible : ¬ RightDivisible (results f) := fun h => by
  obtain ⟨x, hx, _⟩ := h (blank ∅) (blank {0})
  exact absurd (same _ _ _ hx).2 (by decide)

end

/-! ### ∪, ∩ and ∖ -/

section
variable {g : Finset Row → Finset Row → Finset Row} {s : ∀ x y, g x y ⊆ x ∪ y}

theorem onRows_eq {a b c : Table} : onRows g s a b = some c ↔
    a.columns = b.columns ∧ c.columns = a.columns ∧ c.rows = g a.rows b.rows := by
  unfold onRows; split
  · rename_i h
    rw [Option.some.injEq]
    exact ⟨fun k => k ▸ ⟨h, rfl, rfl⟩, fun ⟨_, k, l⟩ => Table.ext k.symm l.symm⟩
  · rename_i h; exact ⟨nofun, fun k => (h k.1).elim⟩
theorem onRows_same (a b c : Table) (h : onRows g s a b = some c) :
    a.columns = b.columns ∧ c.columns = a.columns :=
  ⟨(onRows_eq.mp h).1, (onRows_eq.mp h).2.1⟩
theorem onRows_associative (h : ∀ x y z, g (g x y) z = g x (g y z)) :
    Associative (results (onRows g s)) := fun a b c v => by
  simp only [results, onRows_eq]
  constructor
  · rintro ⟨x, ⟨h1, h2, h3⟩, h4, h5, h6⟩
    have bc := h1.symm.trans (h2.symm.trans h4)
    obtain ⟨y, hy⟩ : ∃ y, onRows g s b c = some y := by simp [onRows, bc]
    obtain ⟨_, y1, y2⟩ := onRows_eq.mp hy
    exact ⟨y, ⟨bc, y1, y2⟩, h1.trans y1.symm, h5.trans h2, by rw [h6, h3, y2, h]⟩
  · rintro ⟨x, ⟨h1, h2, h3⟩, h4, h5, h6⟩
    have ab := h4.trans h2
    obtain ⟨y, hy⟩ : ∃ y, onRows g s a b = some y := by simp [onRows, ab]
    obtain ⟨_, y1, y2⟩ := onRows_eq.mp hy
    exact ⟨y, ⟨ab, y1, y2⟩, (y1.trans ab).trans h1, h5.trans y1.symm, by rw [h6, h3, y2, h]⟩
theorem onRows_commutative (h : ∀ x y, g x y = g y x) : Commutative (results (onRows g s)) :=
  fun a b v => by
    simp only [results, onRows_eq, h a.rows]
    exact ⟨fun ⟨x, y, z⟩ => ⟨x.symm, y.trans x, z⟩, fun ⟨x, y, z⟩ => ⟨x.symm, y.trans x, z⟩⟩
theorem onRows_idempotent (h : ∀ x, g x x = x) : Idempotent (results (onRows g s)) :=
  fun a => onRows_eq.mpr ⟨rfl, rfl, (h _).symm⟩
/-- For ∪ and ∩: `a ○ x ○ a = a` and `x ○ a ○ x = x` say that `x` is above and below `a`. -/
theorem onRows_uniquelyRegular (h : ∀ x y, g x y = g y x)
    (k : ∀ x y, g x (g x y) = g x y) (i : ∀ x, g x x = x) :
    UniquelyRegular (results (onRows g s)) := fun a => by
  have self := onRows_idempotent (s := s) i a
  refine ⟨a, ⟨⟨a, self, self⟩, a, self, self⟩, ?_⟩
  rintro x ⟨⟨y, h1, h2⟩, z, h3, h4⟩
  obtain ⟨c, _, r1⟩ := onRows_eq.mp h1
  obtain ⟨_, _, r2⟩ := onRows_eq.mp h2
  obtain ⟨_, _, r3⟩ := onRows_eq.mp h3
  obtain ⟨_, _, r4⟩ := onRows_eq.mp h4
  refine Table.ext c.symm ?_
  rw [r1, h, k] at r2
  rw [r3, h, k, h] at r4
  exact r4.trans r2.symm

end

theorem diff_rightAutodistributive : RightAutodistributive (results diff) := fun a b c v => by
  simp only [results, diff, onRows_eq]
  constructor
  · rintro ⟨x, ⟨h1, h2, h3⟩, h4, h5, h6⟩
    have ba := h2.symm.trans h4
    obtain ⟨y, hy⟩ : ∃ y, diff b a = some y := by simp [diff, onRows, ba]
    obtain ⟨z, hz⟩ : ∃ z, diff c a = some z := by simp [diff, onRows, h1.symm.trans ba]
    obtain ⟨_, y1, y2⟩ := onRows_eq.mp hy
    obtain ⟨_, z1, z2⟩ := onRows_eq.mp hz
    refine ⟨y, z, ⟨ba, y1, y2⟩, ⟨h1.symm.trans ba, z1, z2⟩, y1.trans (h1.trans z1.symm),
      h5.trans (h2.trans y1.symm), ?_⟩
    rw [h6, h3, y2, z2]; ext r; simp only [mem_sdiff]; tauto
  · rintro ⟨y, z, ⟨ba, y1, y2⟩, ⟨ca, z1, z2⟩, _, h5, h6⟩
    obtain ⟨x, hx⟩ : ∃ x, diff b c = some x := by simp [diff, onRows, ba.trans ca.symm]
    obtain ⟨_, x1, x2⟩ := onRows_eq.mp hx
    refine ⟨x, ⟨ba.trans ca.symm, x1, x2⟩, x1.trans ba, h5.trans (y1.trans x1.symm), ?_⟩
    rw [h6, x2, y2, z2]; ext r; simp only [mem_sdiff]; tauto
/-- `a ∖ a` has no row, so that taking it away changes nothing. -/
theorem diff_jordanIdentity : JordanIdentity (results diff) := fun a b v => by
  simp only [results, diff, onRows_eq]
  constructor
  · rintro ⟨x, y, ⟨h1, h2, h3⟩, ⟨_, h5, h6⟩, _, h8, h9⟩
    refine ⟨y, b, ⟨trivial, h5, h6⟩, ⟨h1.symm.trans h5.symm, rfl, ?_⟩, h1, h8.trans h2, ?_⟩
    · rw [h6, Finset.sdiff_self, sdiff_empty]
    · rw [h9, h6, h3, Finset.sdiff_self, sdiff_empty]
  · rintro ⟨y, z, ⟨_, h2, h3⟩, ⟨h4, h5, h6⟩, h7, h8, h9⟩
    rw [h3, Finset.sdiff_self, sdiff_empty] at h6
    obtain rfl : z = b := Table.ext h5 h6
    refine ⟨v, y, ⟨h7, h8, h9⟩, ⟨trivial, h2, h3⟩, h8.trans h2.symm, rfl, ?_⟩
    rw [h3, Finset.sdiff_self, sdiff_empty]

/-! ### × -/

theorem product_eq {a b c : Table} :
    product a b = some c ↔ Disjoint a.columns b.columns ∧ join a b = c := by
  unfold product; split <;> simp_all
theorem product_commutative : Commutative (results product) := fun a b v => by
  simp only [results, product_eq, join_comm a, disjoint_comm]
theorem product_associative : Associative (results product) := fun a b c v => by
  simp only [results, product_eq]
  constructor
  · rintro ⟨_, ⟨h, rfl⟩, k, rfl⟩
    obtain ⟨k1, k2⟩ := disjoint_union_left.mp k
    exact ⟨_, ⟨k2, rfl⟩, disjoint_union_right.mpr ⟨h, k1⟩, (join_assoc a b c).symm⟩
  · rintro ⟨_, ⟨h, rfl⟩, k, rfl⟩
    obtain ⟨k1, k2⟩ := disjoint_union_right.mp k
    exact ⟨_, ⟨k1, rfl⟩, disjoint_union_left.mpr ⟨k2, h⟩, join_assoc a b c⟩
theorem product_unit (a : Table) : product a unit = some a :=
  product_eq.mpr ⟨disjoint_empty_right _, join_unit a⟩
theorem unit_product (a : Table) : product unit a = some a :=
  (product_commutative _ _ _).mp (product_unit a)

/-! ### ⋈_θ -/

theorem thetaJoin_eq {θ : Row → Bool} {a b c : Table} :
    thetaJoin θ a b = some c ↔ Disjoint a.columns b.columns ∧ select θ (join a b) = c := by
  simp only [thetaJoin, Option.map_eq_some_iff, product_eq]
  exact ⟨fun ⟨_, ⟨h, e⟩, k⟩ => ⟨h, e ▸ k⟩, fun ⟨h, k⟩ => ⟨_, ⟨h, rfl⟩, k⟩⟩
theorem thetaJoin_commutative (θ : Row → Bool) : Commutative (results (thetaJoin θ)) :=
  fun a b v => by simp only [results, thetaJoin_eq, join_comm a, disjoint_comm]

/-! ### When two operands always share no column -/

/-- What × and ⋈_θ have in common. -/
structure Apart (f : Table → Table → Option Table) : Prop where
  disjoint : ∀ a b c, f a b = some c → Disjoint a.columns b.columns
  columns : ∀ a b c, f a b = some c → c.columns = a.columns ∪ b.columns

theorem product_apart : Apart product :=
  ⟨fun _ _ _ h => (product_eq.mp h).1, fun _ _ _ h => (product_eq.mp h).2 ▸ rfl⟩
theorem thetaJoin_apart (θ : Row → Bool) : Apart (thetaJoin θ) :=
  ⟨fun _ _ _ h => (thetaJoin_eq.mp h).1, fun _ _ _ h => (thetaJoin_eq.mp h).2 ▸ rfl⟩

namespace Apart
variable {f : Table → Table → Option Table} (A : Apart f)
include A

theorem left {a b c : Table} (h : f a b = some c) : a.columns ⊆ c.columns :=
  A.columns _ _ _ h ▸ subset_union_left
theorem right {a b c : Table} (h : f a b = some c) : b.columns ⊆ c.columns :=
  A.columns _ _ _ h ▸ subset_union_right
theorem undefined {v : Table} : ¬ f (blank {0}) (blank {0}) = some v := fun h =>
  absurd (A.disjoint _ _ _ h) (by decide)
theorem not_closed : ¬ Closed (results f) := fun h => by
  obtain ⟨_, h⟩ := h (blank {0}) (blank {0}); exact A.undefined h
theorem not_inversible : ¬ Inversible (results f) := fun ⟨e, _, h⟩ => by
  obtain ⟨c, hc⟩ := fresh e.columns
  obtain ⟨_, h, _⟩ := h (blank {c}); exact hc (A.left h)
theorem not_leftInversible : ¬ LeftInversible (results f) := fun ⟨e, _, h⟩ => by
  obtain ⟨c, hc⟩ := fresh e.columns
  obtain ⟨_, h⟩ := h (blank {c}); exact hc (A.right h)
theorem not_rightInversible : ¬ RightInversible (results f) := fun ⟨e, _, h⟩ => by
  obtain ⟨c, hc⟩ := fresh e.columns
  obtain ⟨_, h⟩ := h (blank {c}); exact hc (A.left h)
theorem not_weaklyInversible : ¬ WeaklyInversible (results f) := fun ⟨e, _, h⟩ => by
  obtain ⟨c, hc⟩ := fresh e.columns
  obtain ⟨_, h, _⟩ := h (blank {c}); exact hc (A.left h)
theorem not_anticommutative : ¬ Anticommutative (results f) := fun ⟨_, _, h⟩ => by
  obtain ⟨_, _, h, _⟩ := h (blank {0}) (blank {0}); exact A.undefined h
theorem not_leftAnticommutative : ¬ LeftAnticommutative (results f) := fun ⟨e, _, h⟩ => by
  obtain ⟨c, hc⟩ := fresh e.columns
  obtain ⟨_, ⟨h, _⟩, _⟩ := h (blank {c}); exact hc (A.left h)
theorem not_rightAnticommutative : ¬ RightAnticommutative (results f) := fun ⟨e, _, h⟩ => by
  obtain ⟨c, hc⟩ := fresh e.columns
  obtain ⟨_, ⟨h, _⟩, _⟩ := h (blank {c}); exact hc (A.left h)
theorem not_periodic : ¬ Periodic (results f) := fun ⟨e, _, h⟩ => by
  obtain ⟨c, hc⟩ := fresh e.columns
  obtain ⟨n, h⟩ := h (blank {c})
  cases n with
  | zero => exact hc (h ▸ Finset.Subset.refl _)
  | succ n => obtain ⟨_, _, h⟩ := h; exact hc (A.right h)
theorem not_regular : ¬ Regular (results f) := fun h => by
  obtain ⟨_, _, h, k⟩ := h (blank {0})
  exact absurd ((A.disjoint _ _ _ k).mono_left (A.left h)) (by decide)
theorem not_uniquelyRegular : ¬ UniquelyRegular (results f) := fun h =>
  A.not_regular fun a => by obtain ⟨x, ⟨⟨y, h⟩, _⟩, _⟩ := h a; exact ⟨x, y, h⟩
theorem not_absorbant : ¬ Absorbant (results f) := fun ⟨e, h⟩ => by
  obtain ⟨c, hc⟩ := fresh e.columns
  exact hc (A.left (h (blank {c})).1)
theorem not_leftAbsorbant : ¬ LeftAbsorbant (results f) := fun ⟨e, h⟩ => by
  obtain ⟨c, hc⟩ := fresh e.columns
  exact hc (A.right (h (blank {c})))
theorem not_rightAbsorbant : ¬ RightAbsorbant (results f) := fun ⟨e, h⟩ => by
  obtain ⟨c, hc⟩ := fresh e.columns
  exact hc (A.left (h (blank {c})))
theorem not_idempotent : ¬ Idempotent (results f) := fun h => A.undefined (h (blank {0}))
theorem not_leftDivisible : ¬ LeftDivisible (results f) := fun h => by
  obtain ⟨_, h, _⟩ := h (blank {0}) (blank ∅); exact absurd (A.right h) (by decide)
theorem not_rightDivisible : ¬ RightDivisible (results f) := fun h => by
  obtain ⟨_, h, _⟩ := h (blank {0}) (blank ∅); exact absurd (A.left h) (by decide)

end Apart

/-! ### ⋈_θ, when the same table is used twice

Then it has no column, so it is `unit` or `blank ∅`. -/

theorem no_column {a : Table} (h : a.columns = ∅) : a = unit ∨ a = blank ∅ := by
  have nil : ∀ r ∈ a.rows, r = ∅ := fun r hr => image_eq_empty.mp ((a.valid r hr).2.trans h)
  rcases a.rows.eq_empty_or_nonempty with e | ⟨r, hr⟩
  · exact .inr (Table.ext h e)
  · refine .inl (Table.ext h (Finset.ext fun s => ?_))
    rw [mem_unit]; exact ⟨nil s, fun k => k ▸ nil r hr ▸ hr⟩
variable (θ : Row → Bool)
theorem select_select (a : Table) : select θ (select θ a) = select θ a :=
  Table.ext rfl (filter_true_of_mem fun _ h => (mem_filter.mp h).2)
theorem select_blank (X : Finset ℕ) : select θ (blank X) = blank X :=
  Table.ext rfl (filter_empty _)
theorem unit_thetaJoin (b : Table) : thetaJoin θ unit b = some (select θ b) := by
  rw [thetaJoin, unit_product]; rfl
theorem blank_thetaJoin (b : Table) : thetaJoin θ (blank ∅) b = some (blank b.columns) := by
  refine thetaJoin_eq.mpr ⟨disjoint_empty_left _, Table.ext (empty_union _) ?_⟩
  exact eq_empty_of_forall_notMem fun u h => by
    obtain ⟨_, h, _⟩ := mem_join.mp (mem_filter.mp h).1; exact notMem_empty _ h
theorem thetaJoin_right {a b c : Table} : thetaJoin θ a b = some c ↔ thetaJoin θ b a = some c :=
  thetaJoin_commutative θ a b c
theorem thetaJoin_unit_unit :
    thetaJoin θ unit unit = some unit ∨ thetaJoin θ unit unit = some (blank ∅) := by
  rw [unit_thetaJoin]
  exact (no_column (a := select θ unit) rfl).imp (congrArg some) (congrArg some)
theorem thetaJoin_self {a v : Table} (h : thetaJoin θ a a = some v) :
    (a = unit ∨ a = blank ∅) ∧ (v = a ∨ v = blank ∅) := by
  have c : a.columns = ∅ := disjoint_self.mp (thetaJoin_eq.mp h).1
  obtain rfl | rfl := no_column c
  · refine ⟨.inl rfl, ?_⟩
    rcases thetaJoin_unit_unit θ with k | k <;> rw [k] at h <;> cases h <;> simp
  · rw [blank_thetaJoin] at h; cases h; exact ⟨.inr rfl, .inl rfl⟩
theorem thetaJoin_jordanIdentity : JordanIdentity (results (thetaJoin θ)) := fun a b v => by
  have one (b : Table) : thetaJoin θ b unit = some (select θ b) :=
    (thetaJoin_right θ).mpr (unit_thetaJoin θ b)
  have none (b : Table) : thetaJoin θ b (blank ∅) = some (blank b.columns) :=
    (thetaJoin_right θ).mpr (blank_thetaJoin θ b)
  have key {y : Table} (h : thetaJoin θ a a = some y) (v : Table) :
      (∃ x, thetaJoin θ a b = some x ∧ thetaJoin θ x y = some v) ↔
        ∃ x, thetaJoin θ b y = some x ∧ thetaJoin θ a x = some v := by
    obtain ⟨rfl | rfl, rfl | rfl⟩ := thetaJoin_self θ h <;>
      simp [one, none, unit_thetaJoin, blank_thetaJoin, select_select, select_blank] <;> rfl
  constructor
  · rintro ⟨x, y, h1, h2, h3⟩
    obtain ⟨z, h4, h5⟩ := (key h2 v).mp ⟨x, h1, h3⟩; exact ⟨y, z, h2, h4, h5⟩
  · rintro ⟨y, z, h2, h4, h5⟩
    obtain ⟨x, h1, h3⟩ := (key h2 v).mpr ⟨z, h4, h5⟩; exact ⟨x, y, h1, h2, h3⟩
theorem thetaJoin_powerAssociative : PowerAssociative (results (thetaJoin θ)) :=
  (powerAssociative_iff _).mpr fun a m n => by
    generalize e : lift (thetaJoin θ) = f
    have def_ (a b : Table) : f (some a) (some b) = thetaJoin θ a b := e ▸ rfl
    have undefined (x : Option Table) : f x none = none := e ▸ lift_none _ x
    by_cases c : a.columns = ∅
    · have bb : f (some (blank ∅)) (some (blank ∅)) = some (blank ∅) := by
        rw [def_, blank_thetaJoin]; rfl
      have powers (h : f (some a) (some a) = some a) (n : ℕ) :
          Binary.power f (some a) n = some a := by
        induction n with
        | zero => rfl
        | succ n ih => exact (congrArg (f · (some a)) ih).trans h
      obtain rfl | rfl := no_column c
      · rcases thetaJoin_unit_unit θ with k | k
        · have k := (def_ _ _).trans k
          rw [powers k, powers k, powers k, k]
        · have k := (def_ _ _).trans k
          have bu : f (some (blank ∅)) (some unit) = some (blank ∅) := by
            rw [def_, blank_thetaJoin]; rfl
          have ub : f (some unit) (some (blank ∅)) = some (blank ∅) := by
            rw [def_, thetaJoin_right, blank_thetaJoin]; rfl
          -- all powers but the first are empty
          have powers (n : ℕ) : Binary.power f (some unit) (n + 1) = some (blank ∅) := by
            induction n with
            | zero => exact k
            | succ n ih => exact (congrArg (f · (some unit)) ih).trans bu
          rw [powers]
          cases m <;> cases n <;> try simp only [powers]
          all_goals first | exact k | exact bu | exact ub | exact bb
      · rw [powers bb, powers bb, powers bb, bb]
    · -- a ⋈ a is not defined, nor are the other powers
      have none1 : f (some a) (some a) = none := by
        rw [def_]; exact Option.eq_none_iff_forall_ne_some.mpr fun v h =>
          c (disjoint_self.mp (thetaJoin_eq.mp h).1)
      have none2 (x : Option Table) : f none x = none := by rw [← e]
      have powers (n : ℕ) : Binary.power f (some a) (n + 1) = none := by
        induction n with
        | zero => exact none1
        | succ n ih => exact (congrArg (f · (some a)) ih).trans (none2 _)
      rw [powers]
      cases m <;> cases n <;> try simp only [powers]
      all_goals first | exact none1 | exact none2 _ | exact undefined _
/-- Without any row to keep, ⋈_θ gives none. -/
theorem thetaJoin_false {a b : Table} : ¬ thetaJoin (fun _ => false) a b = some unit := fun h => by
  have := mem_unit.mpr rfl; rw [← (thetaJoin_eq.mp h).2] at this
  exact Bool.false_ne_true (mem_filter.mp this).2

/-! ### ÷ -/

theorem divide_defined {a b c : Table} (h : divide a b = some c) :
    b.columns ⊆ a.columns ∧ c.columns = a.columns \ b.columns := by
  unfold divide at h; split at h
  · cases h; exact ⟨‹_›, rfl⟩
  · cases h
theorem restrict_all {a : Table} {r : Row} (h : r ∈ a.rows) : restrict a.columns r = r :=
  filter_true_of_mem fun _ hp => (a.valid r h).2 ▸ mem_image_of_mem _ hp
/-- Both tables without columns are neutral on the right. -/
theorem divide_no_column (a : Table) {e : Table} (h : e.columns = ∅) : divide a e = some a := by
  have nil : ∀ r ∈ e.rows, r = ∅ := fun r hr => image_eq_empty.mp ((e.valid r hr).2.trans h)
  have sub : e.columns ⊆ a.columns := h ▸ empty_subset _
  rw [divide, ite_eq_left sub, Option.some.injEq]
  have c : a.columns \ e.columns = a.columns := by rw [h, sdiff_empty]
  refine Table.ext c (Finset.ext fun r => ?_)
  simp only [c, mem_filter, mem_image]
  constructor
  · rintro ⟨⟨s, hs, rfl⟩, _⟩; rwa [restrict_all hs]
  · refine fun hr => ⟨⟨r, hr, restrict_all hr⟩, fun s hs => ?_⟩
    rwa [nil s hs, union_empty]
theorem divide_no_left (e : Table) : ¬ ∀ a, ∃ v, divide e a = some v := fun h => by
  obtain ⟨c, hc⟩ := fresh e.columns
  obtain ⟨_, k⟩ := h (blank {c}); exact hc (divide_defined k).1
theorem divide_no_neutral (e : Table) : ¬ Neutral (results divide) e := fun h =>
  divide_no_left e fun a => ⟨a, (h a).2⟩
/-- `a ÷ a` has no column. -/
theorem divide_jordanIdentity : JordanIdentity (results divide) := fun a b v => by
  have self {y : Table} (h : divide a a = some y) (x : Table) : divide x y = some x :=
    divide_no_column x ((divide_defined h).2.trans (Finset.sdiff_self _))
  constructor
  · rintro ⟨x, y, h1, h2, h3⟩
    cases (self h2 x).symm.trans h3
    exact ⟨y, b, h2, self h2 b, h1⟩
  · rintro ⟨y, z, h1, h2, h3⟩
    cases (self h1 b).symm.trans h2
    exact ⟨v, y, h3, h1, self h1 v⟩
theorem divide_not_regular : ¬ Regular (results divide) := fun h => by
  obtain ⟨_, _, _, h⟩ := h (blank {0})
  have k : 0 ∈ (blank {0}).columns := by decide
  rw [(divide_defined h).2] at k; exact (mem_sdiff.mp k).2 (by decide)
theorem divide_not_weaklyInversible : ¬ WeaklyInversible (results divide) := fun ⟨e, n, h⟩ => by
  rcases n with n | n
  · exact divide_no_left e fun a => ⟨a, n a⟩
  have c : e.columns = ∅ := subset_empty.mp (divide_defined (n (blank ∅))).1
  -- unit ÷ x has a row, and blank ∅ ÷ x has none
  obtain ⟨x, h1, _⟩ := h unit
  obtain ⟨y, h2, _⟩ := h (blank ∅)
  have g1 := divide_no_column unit (subset_empty.mp (divide_defined h1).1)
  have g2 := divide_no_column (blank ∅) (subset_empty.mp (divide_defined h2).1)
  exact absurd ((g1.symm.trans h1).trans (g2.symm.trans h2).symm) (by decide)

/-! ### π_X -/

/-- A table with no other columns than X does not change. -/
theorem project_own (a : Table) : project a.columns a = some a := by
  rw [project, dite_eq_left (Subset.refl _), Option.some.injEq]
  refine Table.ext rfl (Finset.ext fun r => ?_)
  rw [mem_image]
  exact ⟨fun ⟨s, hs, e⟩ => e ▸ (restrict_all hs).symm ▸ hs, fun h => ⟨r, h, restrict_all h⟩⟩
theorem project_columns {X : Finset ℕ} {a b : Table} (h : project X a = some b) :
    b.columns = X := by
  unfold project at h; split at h
  · cases h; rfl
  · cases h
theorem project_twice (X : Finset ℕ) (a : Table) :
    (project X a).bind (project X) = project X a := by
  cases h : project X a with
  | none => rfl
  | some b => have := project_own b; rwa [project_columns h] at this

/-! ### ρ_{x→y} -/

theorem rename_defined {x y : ℕ} {a b : Table} (h : rename x y a = some b) :
    (x ∈ a.columns ∧ y ∉ a.columns) ∧ b.columns = insert y (a.columns.erase x) ∧
      b.rows = a.rows.image (·.image (renameCell x y)) := by
  unfold rename at h; split at h
  · cases h; exact ⟨‹_›, rfl, rfl⟩
  · cases h
theorem rename_changes (x y : ℕ) (a : Table) : rename x y a ≠ some a := fun h => by
  obtain ⟨⟨_, h⟩, c, _⟩ := rename_defined h
  rw [c] at h; exact h (mem_insert_self _ _)
theorem rename_twice (x y : ℕ) (a : Table) : (rename x y a).bind (rename x y) = none := by
  cases h : rename x y a with
  | none => rfl
  | some b =>
    refine Option.eq_none_iff_forall_ne_some.mpr fun c k => (rename_defined k).1.2 ?_
    rw [(rename_defined h).2.1]; exact mem_insert_self _ _
/-- The old name can be put back. -/
theorem rename_back {x y : ℕ} {a b : Table} (h : rename x y a = some b) :
    a.columns = insert x (b.columns.erase y) ∧
      a.rows = b.rows.image (·.image (renameCell y x)) := by
  obtain ⟨⟨hx, hy⟩, c, r⟩ := rename_defined h
  constructor
  · rw [c, erase_insert fun k => hy (mem_of_mem_erase k), insert_erase hx]
  · rw [r, image_image]
    refine (image_id.symm.trans (image_congr fun s hs => ?_))
    show s = (s.image (renameCell x y)).image (renameCell y x)
    rw [image_image]
    refine image_id.symm.trans (image_congr fun p hp => ?_)
    have py : p.1 ≠ y := fun e => hy (e ▸ (a.valid s hs).2 ▸ mem_image_of_mem _ hp)
    by_cases px : p.1 = x
    · simp [renameCell, ← px]
    · simp [renameCell, px, py]

/-! ### γ -/

theorem aggregate_columns {X : Finset ℕ} {y : ℕ} {g : Finset Row → Option ℕ} {a b : Table}
    (h : aggregate X y g a = some b) : b.columns = insert y X := by
  unfold aggregate at h; split at h
  · cases h; rfl
  · cases h
theorem aggregate_blank (X : Finset ℕ) (y : ℕ) (g : Finset Row → Option ℕ) :
    aggregate X y g (blank (insert y X)) = some (blank (insert y X)) := by
  rw [aggregate, dite_eq_left (show X ⊆ (blank (insert y X)).columns from subset_insert y X)]; rfl

end Odbas.Table
