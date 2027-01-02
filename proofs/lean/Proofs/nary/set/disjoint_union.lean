import Odbas.SetLists

/-! (Set, ∐) -/

namespace nary.set.disjoint_union
open Odbas

theorem closed : Nary.Closed Odbas.Sets.disjoint := Sets.Disjoint.closed

theorem well_defined : Nary.WellDefined Odbas.Sets.disjoint := Sets.Disjoint.wellDefined

theorem associative : ¬ Nary.Associative Odbas.Sets.disjoint := Sets.Disjoint.not_associative

theorem flexible : ¬ Nary.Flexible Odbas.Sets.disjoint := Sets.Disjoint.not_flexible

theorem commutative : ¬ Nary.Commutative Odbas.Sets.disjoint := Sets.Disjoint.not_commutative

theorem unital : ¬ Nary.Unital Odbas.Sets.disjoint := Sets.Disjoint.not_unital

theorem idempotent : ¬ Nary.Idempotent Odbas.Sets.disjoint := Sets.Disjoint.not_idempotent

theorem cancellative : Nary.Cancellative Odbas.Sets.disjoint := Sets.Disjoint.cancellative

theorem inversible : ¬ Nary.Inversible Odbas.Sets.disjoint := Sets.Disjoint.not_inversible

theorem anticommutative : ¬ Nary.Anticommutative Odbas.Sets.disjoint :=
  Sets.Disjoint.not_anticommutative

theorem absorbant : ¬ Nary.Absorbant Odbas.Sets.disjoint := Sets.Disjoint.not_absorbant

theorem divisible : ¬ Nary.Divisible Odbas.Sets.disjoint :=
  fun h => by
    -- {∅} is the disjoint union of nothing
    obtain ⟨x, k, _⟩ := h [] [] {∅}
    exact Sets.Disjoint.ne_one _ k

theorem preassociative : ¬ Nary.Preassociative Odbas.Sets.disjoint :=
  fun h => by
    -- without any element, nothing tells how many sets there were
    have e : Odbas.Sets.disjoint [∅] = Odbas.Sets.disjoint [∅, ∅] := by
      have z (a : ZFSet.{0}) : ZFSet.prod a ∅ = ∅ := ZFSet.ext fun x => by simp
      have u : (∅ ∪ ∅ : ZFSet.{0}) = ∅ := ZFSet.ext fun x => by simp
      simp [Odbas.Sets.disjoint, Odbas.Sets.marked, z, u]
    have h := h [] [∅] [∅, ∅] [{∅}] (by simp) (by simp) e
    have k : ZFSet.pair (Odbas.Sets.element 1) ∅ ∈ Odbas.Sets.disjoint ([] ++ [∅] ++ [{∅}]) :=
      Sets.Disjoint.mem.mpr ⟨{∅}, rfl, ZFSet.mem_singleton.mpr rfl⟩
    rw [h] at k
    obtain ⟨a, i, j⟩ := Sets.Disjoint.mem.mp k
    cases i; exact ZFSet.notMem_empty _ j

theorem barycentrically_associative : ¬ Nary.BarycentricallyAssociative Odbas.Sets.disjoint :=
  fun h => by
    have h := h [] [{∅}] [] (by simp)
    have k : ZFSet.pair (Odbas.Sets.element 0) ∅ ∈ Odbas.Sets.disjoint ([] ++ [{∅}] ++ []) :=
      Sets.Disjoint.mem.mpr ⟨{∅}, rfl, ZFSet.mem_singleton.mpr rfl⟩
    rw [← h] at k
    obtain ⟨a, i, j⟩ := Sets.Disjoint.mem.mp k
    cases i; exact Sets.Disjoint.not_empty_mem _ j

theorem medial : ¬ Nary.Medial Odbas.Sets.disjoint :=
  fun h => by
    -- ∅ and {∅} are one row, or two columns
    have h := h 0 1 fun _ j => if j = 0 then ∅ else {∅}
    have k : ZFSet.pair (Odbas.Sets.element 1) ∅ ∈ Odbas.Sets.disjoint [∅, {∅}] :=
      Sets.Disjoint.mem.mpr ⟨{∅}, rfl, ZFSet.mem_singleton.mpr rfl⟩
    have l : ZFSet.pair (Odbas.Sets.element 0) (ZFSet.pair (Odbas.Sets.element 1) ∅) ∈
        Odbas.Sets.disjoint [Odbas.Sets.disjoint [∅, {∅}]] := Sets.Disjoint.mem.mpr ⟨_, rfl, k⟩
    have l : ZFSet.pair (Odbas.Sets.element 0) (ZFSet.pair (Odbas.Sets.element 1) ∅) ∈
        Odbas.Sets.disjoint [Odbas.Sets.disjoint [∅], Odbas.Sets.disjoint [{∅}]] := by
      have e : Odbas.Sets.disjoint [Odbas.Sets.disjoint [∅, {∅}]] = Odbas.Sets.disjoint [Odbas.Sets.disjoint [∅], Odbas.Sets.disjoint [{∅}]] := by
        simpa [List.ofFn_succ] using h
      rwa [e] at l
    obtain ⟨a, i, j⟩ := Sets.Disjoint.mem.mp l
    cases i
    obtain ⟨b, i, j⟩ := Sets.Disjoint.mem.mp j
    exact nomatch i

theorem cyclic : ¬ Nary.Cyclic Odbas.Sets.disjoint :=
  fun h => by
  have k : ZFSet.pair (Odbas.Sets.element 0) ∅ ∈ Odbas.Sets.disjoint [{∅}, ∅] := Sets.Disjoint.mem.mpr ⟨{∅}, rfl, ZFSet.mem_singleton.mpr rfl⟩
  rw [h {∅} [∅]] at k
  obtain ⟨a, i, j⟩ := Sets.Disjoint.mem.mp k
  cases i; exact ZFSet.notMem_empty _ j

theorem replication_invariant : ¬ Nary.ReplicationInvariant Odbas.Sets.disjoint :=
  fun h => by
  have k : ZFSet.pair (Odbas.Sets.element 1) ∅ ∈ Odbas.Sets.disjoint (List.replicate 2 [{∅}]).flatten := Sets.Disjoint.mem.mpr ⟨{∅}, rfl, ZFSet.mem_singleton.mpr rfl⟩
  rw [h [{∅}] 1 (List.cons_ne_nil _ _)] at k
  obtain ⟨a, i, j⟩ := Sets.Disjoint.mem.mp k
  cases i

theorem malcev : ¬ Nary.Malcev Odbas.Sets.disjoint :=
  fun h => Sets.Disjoint.ne_one _ (h ∅ {∅}).1

theorem near_unanimity : ¬ Nary.NearUnanimity Odbas.Sets.disjoint :=
  fun h => Sets.Disjoint.ne_one _ (h {∅} ∅ 2 0 (Nat.le_refl 2))

end nary.set.disjoint_union
