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

theorem add_assoc (a b c : ZMod p) : (a + b) + c = a + (b + c) := by
  apply Fin.eq_of_val_eq
  simp [Add.add]
  norm_cast
  ring

theorem add_comm (a b : ZMod p) : a + b = b + a := by
  apply Fin.eq_of_val_eq
  simp [Add.add]
  norm_cast
  ring

theorem add_zero (a : ZMod p) : a + 0 = a := by
  apply Fin.eq_of_val_eq
  simp [Add.add]
  norm_cast
  ring

theorem mul_assoc (a b c : ZMod p) : (a * b) * c = a * (b * c) := by
  apply Fin.eq_of_val_eq
  simp [Mul.mul]
  norm_cast
  ring

end ZMod
