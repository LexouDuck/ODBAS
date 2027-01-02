import Odbas
import Odbas.FiniteCofinite
import Odbas.FiniteCofiniteFacts

/-! (FC(ℕ), id) -/

namespace unary.finite_cofinite.id
open Odbas

theorem well_defined : Unary.WellDefined (id : Odbas.FiniteCofinite → Odbas.FiniteCofinite) :=
  by rintro a b rfl; rfl

theorem closed : Unary.Closed (id : Odbas.FiniteCofinite → Odbas.FiniteCofinite) :=
  fun _ => ⟨_, rfl⟩

theorem has_fixed_point : Unary.HasFixedPoint (id : Odbas.FiniteCofinite → Odbas.FiniteCofinite) :=
  ⟨⊥, rfl⟩

theorem anti_identity : ¬ Unary.AntiIdentity (id : Odbas.FiniteCofinite → Odbas.FiniteCofinite) :=
  fun h => FiniteCofinite.ne (by simpa using h ⊤)

theorem constant : ¬ Unary.Constant (id : Odbas.FiniteCofinite → Odbas.FiniteCofinite) :=
  fun h => FiniteCofinite.ne' (by simpa using h ⊤ ⊥)

theorem unipotent : ¬ Unary.Unipotent (id : Odbas.FiniteCofinite → Odbas.FiniteCofinite) :=
  fun h => FiniteCofinite.ne' (by simpa using h ⊤ ⊥)

theorem surjective : Unary.Surjective (id : Odbas.FiniteCofinite → Odbas.FiniteCofinite) :=
  fun _ => ⟨_, rfl⟩

theorem has_unique_fixed_point :
    ¬ Unary.HasUniqueFixedPoint (id : Odbas.FiniteCofinite → Odbas.FiniteCofinite) :=
  fun ⟨x, _, u⟩ => FiniteCofinite.ne ((u ⊥ rfl).trans (u ⊤ rfl).symm)

theorem identity : Unary.Identity (id : Odbas.FiniteCofinite → Odbas.FiniteCofinite) :=
  fun _ => rfl

theorem involutive : Unary.Involutive (id : Odbas.FiniteCofinite → Odbas.FiniteCofinite) :=
  fun _ => rfl

theorem idempotent : Unary.Idempotent (id : Odbas.FiniteCofinite → Odbas.FiniteCofinite) :=
  fun _ => rfl

end unary.finite_cofinite.id
