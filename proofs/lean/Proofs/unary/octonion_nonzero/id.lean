import Mathlib.Tactic.NormNum
import Odbas
import Odbas.Octonions

/-! (𝕆*, id) -/

namespace unary.octonion_nonzero.id
open Odbas

private theorem two : (⟨1, one_ne_zero⟩ : {x : Odbas.Octonion // x ≠ 0}) ≠ ⟨-1, neg_ne_zero.mpr one_ne_zero⟩ :=
  fun h => by
  have := congrArg (fun x => x.1.1.re) h; norm_num at this

theorem well_defined :
    Unary.WellDefined (id : {x : Odbas.Octonion // x ≠ 0} → {x : Odbas.Octonion // x ≠ 0}) :=
  fun _ _ h => h

theorem closed :
    Unary.Closed (id : {x : Odbas.Octonion // x ≠ 0} → {x : Odbas.Octonion // x ≠ 0}) :=
  fun _ => ⟨_, rfl⟩

theorem has_fixed_point :
    Unary.HasFixedPoint (id : {x : Odbas.Octonion // x ≠ 0} → {x : Odbas.Octonion // x ≠ 0}) :=
  ⟨⟨1, one_ne_zero⟩, rfl⟩

theorem identity :
    Unary.Identity (id : {x : Odbas.Octonion // x ≠ 0} → {x : Odbas.Octonion // x ≠ 0}) :=
  fun _ => rfl

theorem constant :
    ¬ Unary.Constant (id : {x : Odbas.Octonion // x ≠ 0} → {x : Odbas.Octonion // x ≠ 0}) :=
  fun h => two (h _ _)

theorem unipotent :
    ¬ Unary.Unipotent (id : {x : Odbas.Octonion // x ≠ 0} → {x : Odbas.Octonion // x ≠ 0}) :=
  fun h => two (h _ _)

end unary.octonion_nonzero.id
