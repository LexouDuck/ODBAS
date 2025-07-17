import Mathlib.Tactic
import Mathlib.Data.Fin.Basic

/-- Define ZMod p as Fin p, assuming p > 0 -/
def ZMod (p : ℕ) [hp : Fact (p > 0)] : Type := Fin p

namespace ZMod

variable {p : ℕ} [Fact (p > 0)]

instance : Add (ZMod p) where
  add x y := Fin.ofNat (x.val + y.val)

instance : Sub (ZMod p) where
  sub x y := Fin.ofNat (x.val - y.val)

instance : Neg (ZMod p) where
  neg x := Fin.ofNat (-x.val)

instance : Mul (ZMod p) where
  mul x y := Fin.ofNat (x.val * y.val)

instance : OfNat (ZMod p) n where
  ofNat n := Fin.ofNat n

instance : NatCast (ZMod p) where
  natCast n := Fin.ofNat n

-- Part 1: Associativity: (a + b) + b = a + (b + b)
theorem add_assoc_special (a b : ZMod p) : (a + b) + b = a + (b + b) := by
  apply Fin.eq_of_val_eq
  simp [Add.add]
  norm_cast
  ring

-- Part 2: Associativity: (a + b) + c = a + (b + c)
theorem add_assoc_general (a b c : ZMod p) : (a + b) + c = a + (b + c) := by
  apply Fin.eq_of_val_eq
  simp [Add.add]
  norm_cast
  ring

-- Nilpotency in ZMod: Pa = 0
theorem additive_nilpotent (a : ZMod p) : p * a = 0 := by
  apply Fin.eq_of_val_eq
  simp [Mul.mul, NatCast.natCast]  -- Unfold the definitions
  have h : (p * a.val) % p = 0 % p := Nat.mod_eq_zero_of_dvd (Dvd.intro (a.val))
  rw [h]
  simp

end ZMod
