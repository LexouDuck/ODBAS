import Mathlib.Tactic
import Mathlib.Data.Fin.Basic

/-- Define ZMod p as Fin p, assuming p > 0 -/
def ZMod (p : ℕ) [hp : Fact (p > 0)] : Type := Fin p

namespace ZMod

variable {p : ℕ} [hp : Fact (p > 0)]

instance : Add (ZMod p) where
  add x y := Fin.ofNat' (x.val + y.val) hp.out

instance : Sub (ZMod p) where
  sub x y := Fin.ofNat' (x.val + (p - y.val)) hp.out

instance : Neg (ZMod p) where
  neg x := Fin.ofNat' (p - x.val) hp.out

instance : Mul (ZMod p) where
  mul x y := Fin.ofNat' (x.val * y.val) hp.out

instance : OfNat (ZMod p) (n : ℕ) where
  ofNat := Fin.ofNat' n hp.out

instance : NatCast (ZMod p) where
  natCast n := Fin.ofNat' n hp.out

-- Flexible Property (Interpreted as Associativity): (a + b) + b = a + (b + b)
theorem flexible_property_special (a b : ZMod p) : (a + b) + b = a + (b + b) := by
  apply Fin.eq_of_val_eq
  simp [Add.add, Fin.ofNat']
  rw [Nat.add_assoc, Nat.add_mod, Nat.mod_mod]
  rfl

-- Flexible Property (Interpreted as Associativity): (a + b) + c = a + (b + c)
theorem flexible_property_general (a b c : ZMod p) : (a + b) + c = a + (b + c) := by
  apply Fin.eq_of_val_eq
  simp [Add.add, Fin.ofNat']
  rw [Nat.add_assoc, Nat.add_mod, Nat.mod_mod]
  rfl

end ZMod
