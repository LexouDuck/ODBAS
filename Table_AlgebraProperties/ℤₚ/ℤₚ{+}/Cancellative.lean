import Mathlib.Data.Fin.Basic

-- Define the integers modulo p
def ZMod (p : Nat) : Type := Fin p

namespace ZMod

variable (p : Nat)

-- Define addition in ZMod p
def add (a b : ZMod p) : ZMod p := Fin.ofNat' (a.val + b.val) p

-- Define instances for arithmetic operations
instance : Add (ZMod p) := ⟨add p⟩
instance : Zero (ZMod p) := ⟨0⟩
instance : Neg (ZMod p) := ⟨fun a => Fin.ofNat' (p - a.val) p⟩
instance : Sub (ZMod p) := ⟨fun a b => a + -b⟩

-- Helper lemma for modulo arithmetic
lemma mod_add_eq (a b : Nat) : (a + b) % p = (a % p + b % p) % p :=
  Nat.add_mod _ _ _

-- Associative property with cleaner proof
theorem add_assoc (a b c : ZMod p) : (a + b) + c = a + (b + c) := by
  apply Fin.eq_of_val_eq
  simp only [Add.add, add, Fin.ofNat']
  rw [mod_add_eq, mod_add_eq]
  exact Nat.add_assoc _ _ _

-- Cancellative property with optimized proof
theorem add_left_cancel (a b c : ZMod p) : a + b = a + c → b = c := by
  intro h
  apply Fin.eq_of_val_eq
  have : (-a + a) + b = (-a + a) + c := by
    rw [← add_assoc, ← add_assoc, h]
  simp only [Add.add, add, Neg.neg, neg, Fin.ofNat', Zero.zero] at this ⊢
  rw [Nat.sub_add_cancel (Fin.is_le a), Nat.mod_self, Nat.zero_add] at this
  exact this

end ZMod
