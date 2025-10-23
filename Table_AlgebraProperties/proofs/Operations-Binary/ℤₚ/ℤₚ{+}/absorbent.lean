import Mathlib.Tactic
import Mathlib.Data.Fin.Basic

/-- Define ZMod p as Fin p, assuming p > 0 -/
def ZMod (p : ℕ) [Fact (p > 0)] : Type := Fin p

namespace ZMod

variable {p : ℕ} [hp : Fact (p > 0)]

-- Addition mod p
instance : Add (ZMod p) where
  add x y := Fin.ofNat (x.val + y.val)

-- Subtraction mod p: add additive inverse
instance : Sub (ZMod p) where
  sub x y := Fin.ofNat (x.val + (p - y.val))

-- Negation mod p
instance : Neg (ZMod p) where
  neg x := Fin.ofNat (p - x.val)

-- Multiplication mod p
instance : Mul (ZMod p) where
  mul x y := Fin.ofNat (x.val * y.val)

-- Literal number
instance : OfNat (ZMod p) (n : ℕ) where
  ofNat := Fin.ofNat n

instance : NatCast (ZMod p) where
  natCast := Fin.ofNat

/-- Specific associativity: (a + b) + b = a + (b + b) -/
theorem add_assoc_special (a b : ZMod p) : (a + b) + b = a + (b + b) := by
  apply Fin.eq_of_val_eq
  simp [Add.add, Fin.ofNat]
  norm_cast
  ring

/-- General associativity: (a + b) + c = a + (b + c) -/
theorem add_assoc (a b c : ZMod p) : (a + b) + c = a + (b + c) := by
  apply Fin.eq_of_val_eq
  simp [Add.add, Fin.ofNat]
  norm_cast
  ring

/-- Demonstrates that `a + 0 = 0` is not true for all a (unless a = 0) -/
theorem not_absorbent (hp2 : Fact (p > 2)) : ¬(∀ a : ZMod p, a + 0 = 0) := by
  intro h
  let a : ZMod p := 1
  have := h a
  apply Fin.eq_of_val_eq at this
  simp [Add.add, NatCast.natCast, OfNat.ofNat] at this
  norm_cast at this
  exact Nat.one_ne_zero this

end ZMod
