import Mathlib.Tactic
import Mathlib.Data.Fin.Basic

/-- Define `ZMod p` as `Fin p`, assuming `p > 0`. -/
def ZMod (p : ℕ) [Fact (p > 0)] : Type := Fin p

namespace ZMod

variable {p : ℕ} [Fact (p > 0)]

instance : Add (ZMod p) where
  add x y := Fin.ofNat (x.val + y.val)

instance : Sub (ZMod p) where
  sub x y := Fin.ofNat (x.val + (p - y.val) % p)

instance : Neg (ZMod p) where
  neg x := Fin.ofNat (p - x.val)

instance : Mul (ZMod p) where
  mul x y := Fin.ofNat (x.val * y.val)

instance : OfNat (ZMod p) (n : ℕ) where
  ofNat := Fin.ofNat n

instance : NatCast (ZMod p) where
  natCast := Fin.ofNat

/-- Associativity of addition (specific case): `(a + b) + b = a + (b + b)` -/
theorem add_assoc_special (a b : ZMod p) : (a + b) + b = a + (b + b) := by
  apply Fin.eq_of_val_eq
  simp [Add.add, Fin.ofNat]
  norm_cast
  ring

/-- Associativity of addition (general case). -/
theorem add_assoc (a b c : ZMod p) : (a + b) + c = a + (b + c) := by
  apply Fin.eq_of_val_eq
  simp [Add.add, Fin.ofNat]
  norm_cast
  ring

/-- Commutativity of addition: `a + b = b + a` -/
theorem add_comm (a b : ZMod p) : a + b = b + a := by
  apply Fin.eq_of_val_eq
  simp [Add.add, Fin.ofNat]
  norm_cast
  ring

end ZMod
