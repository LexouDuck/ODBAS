import Mathlib.Tactic.NormNum.Prime
import Odbas
import Odbas.Groups
import Odbas.Prufer

/-! (ℤ(p^∞), id) -/

namespace unary.prufer.id
open Odbas

private noncomputable def i : Prufer 2 := ⟨Units.mk0 Complex.I Complex.I_ne_zero, 2, by
  ext; push_cast; simp [Complex.I_pow_four]⟩
private theorem ii : i * i ≠ 1 := fun h => by
  have : Complex.I * Complex.I = 1 := congrArg (fun z => z.1.val) h
  rw [Complex.I_mul_I] at this; norm_num at this
private theorem ne : i ≠ 1 := fun h => ii (by rw [h, one_mul])

theorem well_defined :
    ∀ (p : ℕ) [Fact p.Prime], Unary.WellDefined (id : Odbas.Prufer p → Odbas.Prufer p) :=
  fun _ _ => fun _ _ h => h

theorem closed : ∀ (p : ℕ) [Fact p.Prime], Unary.Closed (id : Odbas.Prufer p → Odbas.Prufer p) :=
  fun _ _ => fun _ => ⟨_, rfl⟩

theorem has_fixed_point :
    ∀ (p : ℕ) [Fact p.Prime], Unary.HasFixedPoint (id : Odbas.Prufer p → Odbas.Prufer p) :=
  fun _ _ => ⟨1, rfl⟩

theorem identity :
    ∀ (p : ℕ) [Fact p.Prime], Unary.Identity (id : Odbas.Prufer p → Odbas.Prufer p) :=
  fun _ _ => fun _ => rfl

theorem constant :
    ¬ ∀ (p : ℕ) [Fact p.Prime], Unary.Constant (id : Odbas.Prufer p → Odbas.Prufer p) :=
  fun h => ne (h 2 (i) (1))

theorem unipotent :
    ¬ ∀ (p : ℕ) [Fact p.Prime], Unary.Unipotent (id : Odbas.Prufer p → Odbas.Prufer p) :=
  fun h => ne (h 2 (i) (1))

end unary.prufer.id
