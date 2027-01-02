import Odbas.SetLists

/-! (Set, ⋂) -/

namespace nary.set.inter
open Odbas

theorem closed : PartialNary.Closed Odbas.Sets.Inter := Sets.Inter.closed

theorem well_defined : PartialNary.WellDefined Odbas.Sets.Inter := Sets.Inter.wellDefined

theorem associative : PartialNary.Associative Odbas.Sets.Inter := Sets.Inter.associative

theorem flexible : PartialNary.Flexible Odbas.Sets.Inter := Sets.Inter.flexible

theorem commutative : PartialNary.Commutative Odbas.Sets.Inter := Sets.Inter.commutative

theorem unital : ¬ PartialNary.Unital Odbas.Sets.Inter := Sets.Inter.not_unital

theorem idempotent : PartialNary.Idempotent Odbas.Sets.Inter := Sets.Inter.idempotent

theorem cancellative : ¬ PartialNary.Cancellative Odbas.Sets.Inter := Sets.Inter.not_cancellative

theorem inversible : ¬ PartialNary.Inversible Odbas.Sets.Inter := Sets.Inter.not_inversible

theorem anticommutative : ¬ PartialNary.Anticommutative Odbas.Sets.Inter :=
  Sets.Inter.not_anticommutative

theorem absorbant : PartialNary.Absorbant Odbas.Sets.Inter := Sets.Inter.absorbant

theorem near_unanimity : ¬ PartialNary.NearUnanimity Odbas.Sets.Inter :=
  fun h =>
  ZFSet.notMem_empty ∅ (((h {∅} ∅ 2 0 (Nat.le_refl 2)).2 ∅).mp (ZFSet.mem_singleton.mpr rfl) ∅ (by simp))

theorem malcev : ¬ PartialNary.Malcev Odbas.Sets.Inter :=
  fun h =>
  ZFSet.notMem_empty ∅ (((h ∅ {∅}).1.2 ∅).mp (ZFSet.mem_singleton.mpr rfl) ∅ (by simp))

theorem conservative : ¬ PartialNary.Conservative Odbas.Sets.Inter :=
  fun h => by
  -- {∅} and {{∅}} have nothing in common
  obtain ⟨v, k, m⟩ := h [{∅}, {{∅}}] (List.cons_ne_nil _ _)
  have all : ∀ x, x ∉ v := fun x hx => by
    have a := ZFSet.mem_singleton.mp ((k.2 x).mp hx {∅} (by simp))
    have b := ZFSet.mem_singleton.mp ((k.2 x).mp hx {{∅}} (by simp))
    exact ZFSet.notMem_empty ∅ ((ZFSet.ext_iff.mp (a.symm.trans b) ∅).mpr (ZFSet.mem_singleton.mpr rfl))
  rcases List.mem_cons.mp m with rfl | m
  · exact all ∅ (ZFSet.mem_singleton.mpr rfl)
  · cases List.mem_singleton.mp m; exact all {∅} (ZFSet.mem_singleton.mpr rfl)

end nary.set.inter
