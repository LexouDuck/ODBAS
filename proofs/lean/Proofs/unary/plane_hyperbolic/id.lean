import Mathlib.Tactic.NormNum
import Odbas
import Odbas.LineFacts

/-! (ℒ(H²), id) -/

namespace unary.plane_hyperbolic.id
open Odbas

private theorem two : (Quot.mk _ ⟨1, 0, 0, by norm_num⟩ : Odbas.Undirected (-1)) ≠ Quot.mk _ ⟨0, 1, 0, by norm_num⟩ :=
  fun h => by
  have := congrArg (Quot.lift (fun l : Line _ => l.x * l.x) fun _ _ e => by subst e; simp [Line.reverse]) h
  norm_num at this

theorem well_defined :
    Unary.WellDefined (id : Odbas.Undirected (-1) → Odbas.Undirected (-1)) :=
  fun _ _ h => h

theorem closed : Unary.Closed (id : Odbas.Undirected (-1) → Odbas.Undirected (-1)) :=
  fun _ => ⟨_, rfl⟩

theorem has_fixed_point :
    Unary.HasFixedPoint (id : Odbas.Undirected (-1) → Odbas.Undirected (-1)) :=
  ⟨Quot.mk _ ⟨1, 0, 0, by norm_num⟩, rfl⟩

theorem identity : Unary.Identity (id : Odbas.Undirected (-1) → Odbas.Undirected (-1)) :=
  fun _ => rfl

theorem constant : ¬ Unary.Constant (id : Odbas.Undirected (-1) → Odbas.Undirected (-1)) :=
  fun h => two (h _ _)

theorem unipotent :
    ¬ Unary.Unipotent (id : Odbas.Undirected (-1) → Odbas.Undirected (-1)) :=
  fun h => two (h _ _)

end unary.plane_hyperbolic.id
