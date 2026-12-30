import Mathlib.Algebra.Group.End
import Mathlib.Data.Fintype.Perm
import Mathlib.Logic.Equiv.Fin.Rotate
import Odbas
import Odbas.Groups

/-! (Sₙ, id) -/

namespace unary.symmetric.id
open Odbas
variable (n : ℕ)
set_option linter.unusedSectionVars false

theorem well_defined : Unary.WellDefined (id : Equiv.Perm (Fin n) → Equiv.Perm (Fin n)) :=
  fun _ _ h => h

theorem closed : Unary.Closed (id : Equiv.Perm (Fin n) → Equiv.Perm (Fin n)) :=
  fun _ => ⟨_, rfl⟩

theorem has_fixed_point :
    Unary.HasFixedPoint (id : Equiv.Perm (Fin n) → Equiv.Perm (Fin n)) := ⟨1, rfl⟩

theorem identity : Unary.Identity (id : Equiv.Perm (Fin n) → Equiv.Perm (Fin n)) :=
  fun _ => rfl

theorem constant :
    ¬ ∀ (n : ℕ), Unary.Constant (id : Equiv.Perm (Fin n) → Equiv.Perm (Fin n)) :=
  fun h => by
    exact absurd (h 2 1 (Equiv.swap 0 1)) (by decide)

theorem unipotent :
    ¬ ∀ (n : ℕ), Unary.Unipotent (id : Equiv.Perm (Fin n) → Equiv.Perm (Fin n)) :=
  fun h => by
    exact absurd (h 2 1 (Equiv.swap 0 1)) (by decide)

end unary.symmetric.id
