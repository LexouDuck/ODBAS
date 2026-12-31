import Odbas.Unary

/-! What fails for a function on a part of a set, such as ℕ among the real numbers, fails on the whole
set. `g` is a function on the part `T`, and `ι` says which element of `S` each element of `T` is. -/

namespace Odbas.UnaryPart
open Unary
variable {S : Type u} {T : Type v}

/-- On the part, `f` is `g`. -/
structure Of (f : S → S) (g : T → T) (ι : T → S) : Prop where
  injective {a b : T} : ι a = ι b → a = b
  same (a : T) : f (ι a) = ι (g a)

variable {f : S → S} {g : T → T} {ι : T → S} (p : Of f g ι)
include p

theorem eq {a b : T} : ι a = ι b ↔ a = b := ⟨p.injective, fun h => h ▸ rfl⟩
theorem power (a : T) (n : Nat) : Unary.power f (ι a) n = ι (Unary.power g a n) := by
  induction n with
  | zero => rfl
  | succ n ih => exact (congrArg f ih).trans (p.same _)
theorem identity : ¬ Identity g → ¬ Identity f := mt fun h a => by
  simpa only [p.same, eq p] using h (ι a)
theorem antiIdentity : ¬ AntiIdentity g → ¬ AntiIdentity f := mt fun h a => by
  simpa only [p.same, eq p, ne_eq] using h (ι a)
theorem constant : ¬ Constant g → ¬ Constant f := mt fun h a b => by
  simpa only [p.same, eq p] using h (ι a) (ι b)
theorem involutive : ¬ Involutive g → ¬ Involutive f := mt fun h a => by
  simpa only [p.same, eq p] using h (ι a)
theorem idempotent : ¬ Idempotent g → ¬ Idempotent f := mt fun h a => by
  simpa only [p.same, eq p] using h (ι a)
theorem unipotent : ¬ Unipotent g → ¬ Unipotent f := mt fun h a b => by
  simpa only [p.same, eq p] using h (ι a) (ι b)
theorem potent : ¬ Potent g → ¬ Potent f := mt fun h a => by
  obtain ⟨n, h⟩ := h (ι a)
  rw [power p, p.same] at h; exact ⟨n, p.injective h⟩
theorem injective : ¬ Injective g → ¬ Injective f := mt fun h a b n e =>
  h (ι a) (ι b) (fun e => n (p.injective e)) (by rw [p.same, p.same, e])
theorem additive [Add S] [Add T] (add : ∀ a b, ι (a + b) = ι a + ι b) : ¬ Additive g → ¬ Additive f :=
  mt fun h a b => by simpa only [← add, p.same, eq p] using h (ι a) (ι b)
theorem multiplicative [Mul S] [Mul T] (mul : ∀ a b, ι (a * b) = ι a * ι b) :
    ¬ Multiplicative g → ¬ Multiplicative f :=
  mt fun h a b => by simpa only [← mul, p.same, eq p] using h (ι a) (ι b)
theorem even [Neg S] [Neg T] (neg : ∀ a, ι (-a) = -ι a) : ¬ Even g → ¬ Even f :=
  mt fun h a => by simpa only [← neg, p.same, eq p] using h (ι a)
theorem odd [Neg S] [Neg T] (neg : ∀ a, ι (-a) = -ι a) : ¬ Odd g → ¬ Odd f :=
  mt fun h a => by simpa only [← neg, p.same, eq p] using h (ι a)

end Odbas.UnaryPart
