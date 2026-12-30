import Mathlib.Data.Int.Notation
import Mathlib.Data.Nat.Notation
import Mathlib.Tactic.NormNum
import Odbas

/-! (ℤ*, id) -/

namespace unary.int_nonzero.id
open Odbas

private theorem two : (⟨1, by norm_num⟩ : {x : ℤ // x ≠ 0}) ≠ ⟨2, by norm_num⟩ :=
  fun h => by simpa using congrArg Subtype.val h

theorem well_defined : Unary.WellDefined (id : {x : ℤ // x ≠ 0} → {x : ℤ // x ≠ 0}) :=
  fun _ _ h => h

theorem closed : Unary.Closed (id : {x : ℤ // x ≠ 0} → {x : ℤ // x ≠ 0}) :=
  fun _ => ⟨_, rfl⟩

theorem has_fixed_point : Unary.HasFixedPoint (id : {x : ℤ // x ≠ 0} → {x : ℤ // x ≠ 0}) :=
  ⟨⟨1, by norm_num⟩, rfl⟩

theorem identity : Unary.Identity (id : {x : ℤ // x ≠ 0} → {x : ℤ // x ≠ 0}) :=
  fun _ => rfl

theorem constant : ¬ Unary.Constant (id : {x : ℤ // x ≠ 0} → {x : ℤ // x ≠ 0}) :=
  fun h => two (h _ _)

theorem unipotent : ¬ Unary.Unipotent (id : {x : ℤ // x ≠ 0} → {x : ℤ // x ≠ 0}) :=
  fun h => two (h _ _)

end unary.int_nonzero.id
