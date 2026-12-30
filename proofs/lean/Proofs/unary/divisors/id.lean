import Mathlib.Tactic.IntervalCases
import Odbas
import Odbas.Divisors

/-! (Div(n), id) -/

namespace unary.divisors.id
open Odbas

private theorem ne : (⊥ : Divisors 2) ≠ ⊤ := Divisors.bot_ne_top (by decide)

theorem well_defined :
    ∀ (n : ℕ) [NeZero n], Unary.WellDefined (id : Odbas.Divisors n → Odbas.Divisors n) :=
  fun _ _ => fun _ _ h => h

theorem closed : ∀ (n : ℕ) [NeZero n], Unary.Closed (id : Odbas.Divisors n → Odbas.Divisors n) :=
  fun _ _ => fun _ => ⟨_, rfl⟩

theorem has_fixed_point :
    ∀ (n : ℕ) [NeZero n], Unary.HasFixedPoint (id : Odbas.Divisors n → Odbas.Divisors n) :=
  fun _ _ => ⟨⊤, rfl⟩

theorem identity :
    ∀ (n : ℕ) [NeZero n], Unary.Identity (id : Odbas.Divisors n → Odbas.Divisors n) :=
  fun _ _ => fun _ => rfl

theorem constant :
    ¬ ∀ (n : ℕ) [NeZero n], Unary.Constant (id : Odbas.Divisors n → Odbas.Divisors n) :=
  fun h => ne.symm (h 2 ((⊤ : Divisors 2)) (⊥))

theorem unipotent :
    ¬ ∀ (n : ℕ) [NeZero n], Unary.Unipotent (id : Odbas.Divisors n → Odbas.Divisors n) :=
  fun h => ne.symm (h 2 ((⊤ : Divisors 2)) (⊥))

end unary.divisors.id
