import Mathlib.Tactic
import Mathlib.Data.Fin.Basic

/-- Define ZMod p as Fin p, assuming p ≠ 0 -/
def ZMod (p : ℕ) [Fact (p ≠ 0)] := Fin p

namespace ZMod

variable {p : ℕ} [Fact (p ≠ 0)]

instance : Add (ZMod p) where
  add x y := ⟨(x.val + y.val) % p, Nat.mod_lt _ (Nat.pos_of_ne_zero Fact.out)⟩

instance : Sub (ZMod p) where
  sub x y := ⟨(x.val + (p - y.val % p)) % p, Nat.mod_lt _ (Nat.pos_of_ne_zero Fact.out)⟩

instance : Neg (ZMod p) where
  neg x := ⟨(p - x.val) % p, Nat.mod_lt _ (Nat.pos_of_ne_zero Fact.out)⟩

instance : Mul (ZMod p) where
  mul x y := ⟨(x.val * y.val) % p, Nat.mod_lt _ (Nat.pos_of_ne_zero Fact.out)⟩

instance : OfNat (ZMod p) (n : ℕ) where
  ofNat := ⟨n % p, Nat.mod_lt _ (Nat.pos_of_ne_zero Fact.out)⟩

theorem add_assoc (a b c : ZMod p) : (a + b) + c = a + (b + c) := by
  apply Fin.eq_of_val_eq
  simp only [Add.add]
  exact Nat.add_mod _ _ _

theorem add_comm (a b : ZMod p) : a + b = b + a := by
  apply Fin.eq_of_val_eq
  simp only [Add.add]
  exact Nat.add_comm _ _

theorem add_zero (a : ZMod p) : a + 0 = a := by
  apply Fin.eq_of_val_eq
  simp only [Add.add, OfNat.ofNat]
  exact Nat.mod_eq_of_lt a.isLt

theorem mul_assoc (a b c : ZMod p) : (a * b) * c = a * (b * c) := by
  apply Fin.eq_of_val_eq
  simp only [Mul.mul]
  exact Nat.mul_mod _ _ _

end ZMod
