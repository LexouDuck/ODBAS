import Odbas
import Odbas.FiniteCofinite
import Odbas.FiniteCofiniteFacts

/-! (FC(ℕ), …ᶜ) -/

namespace unary.finite_cofinite.compl
open Odbas

theorem well_defined : Unary.WellDefined ((·ᶜ) : Odbas.FiniteCofinite → Odbas.FiniteCofinite) :=
  by rintro a b rfl; rfl

theorem closed : Unary.Closed ((·ᶜ) : Odbas.FiniteCofinite → Odbas.FiniteCofinite) :=
  fun _ => ⟨_, rfl⟩

theorem has_fixed_point : ¬ Unary.HasFixedPoint ((·ᶜ) : Odbas.FiniteCofinite → Odbas.FiniteCofinite) :=
  fun ⟨a, h⟩ => by
  have : Nontrivial FiniteCofinite := ⟨⊥, ⊤, FiniteCofinite.ne⟩; exact compl_ne_self h

theorem identity : ¬ Unary.Identity ((·ᶜ) : Odbas.FiniteCofinite → Odbas.FiniteCofinite) :=
  fun h => FiniteCofinite.ne (by simpa using h ⊤)

theorem anti_identity : Unary.AntiIdentity ((·ᶜ) : Odbas.FiniteCofinite → Odbas.FiniteCofinite) :=
  fun a h => absurd h (by
  have : Nontrivial FiniteCofinite := ⟨⊥, ⊤, FiniteCofinite.ne⟩; exact compl_ne_self)

theorem constant : ¬ Unary.Constant ((·ᶜ) : Odbas.FiniteCofinite → Odbas.FiniteCofinite) :=
  fun h => FiniteCofinite.ne (by simpa using h ⊤ ⊥)

theorem involutive : Unary.Involutive ((·ᶜ) : Odbas.FiniteCofinite → Odbas.FiniteCofinite) :=
  compl_compl

theorem idempotent : ¬ Unary.Idempotent ((·ᶜ) : Odbas.FiniteCofinite → Odbas.FiniteCofinite) :=
  fun h => FiniteCofinite.ne' (by simpa using h ⊤)

theorem unipotent : ¬ Unary.Unipotent ((·ᶜ) : Odbas.FiniteCofinite → Odbas.FiniteCofinite) :=
  fun h => FiniteCofinite.ne' (by simpa using h ⊤ ⊥)

theorem surjective : Unary.Surjective ((·ᶜ) : Odbas.FiniteCofinite → Odbas.FiniteCofinite) :=
  fun a => ⟨aᶜ, compl_compl a⟩

end unary.finite_cofinite.compl
