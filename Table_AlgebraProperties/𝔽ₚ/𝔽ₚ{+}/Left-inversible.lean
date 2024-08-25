import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.GroupAction.Defs

-- Define the finite field F_p
def F_p (p : ℕ) [hp : Fact (Nat.Prime p)] := ZMod p

namespace F_p

variables {p : ℕ} [hp : Fact (Nat.Prime p)]

-- The type F_p p is the same as ZMod p
example : Type := F_p p

-- The additive group operation for F_p is defined as addition modulo p
instance : AddCommGroup (F_p p) := ZMod.addCommGroup p

-- The identity element in this group is 0
example : (0 : F_p p) = ZMod.zero p := rfl

-- The inverse of an element a in F_p under addition is -a
example (a : F_p p) : -a + a = 0 := add_left_neg a

end F_p
