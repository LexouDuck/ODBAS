import data.zmod.basic
import group_theory.group_action.defs

-- Define the finite field F_p
def F_p (p : ℕ) [fact (nat.prime p)] := zmod p

namespace F_p

variables {p : ℕ} [fact (nat.prime p)]

-- The set F_p is zmod p
example : Type := F_p p

-- The additive group operation is defined as addition modulo p
instance : add_comm_group (F_p p) := zmod.add_comm_group p

-- The identity element in this group is 0
example : (0 : F_p p) = (zmod.zero p) := rfl

-- The inverse of an element a in F_p under addition is -a
example (a : F_p p) : -a + a = 0 := add_left_neg a

end F_p
