import Mathlib.Algebra.Ring.Basic
import Mathlib.Data.Prod.Basic
import Mathlib.Tactic

class NonAssocRing (α : Type) extends AddCommGroup α, Mul α where
  mul_add : ∀ a b c : α, a * (b + c) = a * b + a * c
  add_mul : ∀ a b c : α, (a + b) * c = a * c + b * c
  right_alternative : ∀ a b : α, (a * b) * b = a * (b * b) 
  not_associative : ∃ a b c : α, (a * b) * c ≠ a * (b * c) 

def Sedenion := ℤ × ℤ 

instance : NonAssocRing Sedenion where
  mul := fun a b => (a.1 * b.1 - a.2 * b.2, a.1 * b.2 + a.2 * b.1) -- Define multiplication

  mul_add := by
    intro a b c
    simp
    constructor
    ring
    ring

  add_mul := by
    intro a b c
    simp
    constructor
    ring
    ring

  right_alternative := by
    intro a b
    simp
    constructor
    ring
    ring

  not_associative := by
    use (1, 0), (1, 1), (0, 1)
    simp
    norm_num

instance : Add Sedenion where
  add := fun a b => (a.1 + b.1, a.2 + b.2)

instance : AddCommGroup Sedenion where
  add := Add.add
  add_assoc := by
    intro a b c
    simp
    constructor
    ring
    ring
  zero := (0, 0)
  add_zero := by
    intro a
    simp
  zero_add := by
    intro a
    simp
  neg := fun a => (-a.1, -a.2)
  add_left_neg := by
    intro a
    simp
  add_comm := by
    intro a b
    simp
    constructor
    ring
    ring

#eval ((1, 0) * (1, 1)) * (0, 1)
#eval (1, 0) * ((1, 1) * (0, 1))
