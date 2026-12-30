import Mathlib.GroupTheory.SpecificGroups.Alternating
import Odbas

/-! (Aₙ, id) -/

namespace unary.alternating.id
open Odbas
variable (n : ℕ) [Fact (2 ≤ n)]
set_option linter.unusedSectionVars false

theorem well_defined :
    Unary.WellDefined (id : alternatingGroup (Fin n) → alternatingGroup (Fin n)) :=
  fun _ _ h => h

theorem closed : Unary.Closed (id : alternatingGroup (Fin n) → alternatingGroup (Fin n)) :=
  fun _ => ⟨_, rfl⟩

theorem has_fixed_point :
    Unary.HasFixedPoint (id : alternatingGroup (Fin n) → alternatingGroup (Fin n)) :=
  ⟨1, rfl⟩

theorem identity :
    Unary.Identity (id : alternatingGroup (Fin n) → alternatingGroup (Fin n)) :=
  fun _ => rfl

theorem constant :
    ¬ ∀ (n : ℕ) [Fact (2 ≤ n)], Unary.Constant (id : alternatingGroup (Fin n) → alternatingGroup (Fin n)) :=
  fun h => by
    have : Fact (2 ≤ 3) := ⟨by decide⟩
    exact absurd (h 3 1 ⟨finRotate 3, Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩) (by decide)

theorem unipotent :
    ¬ ∀ (n : ℕ) [Fact (2 ≤ n)], Unary.Unipotent (id : alternatingGroup (Fin n) → alternatingGroup (Fin n)) :=
  fun h => by
    have : Fact (2 ≤ 3) := ⟨by decide⟩
    exact absurd (h 3 1 ⟨finRotate 3, Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩) (by decide)

end unary.alternating.id
