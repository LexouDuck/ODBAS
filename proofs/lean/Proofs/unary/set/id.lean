import Mathlib.SetTheory.ZFC.Basic
import Odbas

/-! (Set, id) -/

namespace unary.set.id
open Odbas

private theorem two : (∅ : ZFSet.{0}) ≠ {∅} := fun h => by
  have : (∅ : ZFSet.{0}) ∈ ({∅} : ZFSet.{0}) := ZFSet.mem_singleton.mpr rfl
  rw [← h] at this; exact ZFSet.notMem_empty _ this

theorem well_defined : Unary.WellDefined (id : ZFSet.{0} → ZFSet.{0}) := fun _ _ h => h

theorem closed : Unary.Closed (id : ZFSet.{0} → ZFSet.{0}) := fun _ => ⟨_, rfl⟩

theorem has_fixed_point : Unary.HasFixedPoint (id : ZFSet.{0} → ZFSet.{0}) := ⟨∅, rfl⟩

theorem identity : Unary.Identity (id : ZFSet.{0} → ZFSet.{0}) := fun _ => rfl

theorem constant : ¬ Unary.Constant (id : ZFSet.{0} → ZFSet.{0}) := fun h => two (h _ _)

theorem unipotent : ¬ Unary.Unipotent (id : ZFSet.{0} → ZFSet.{0}) := fun h => two (h _ _)

end unary.set.id
