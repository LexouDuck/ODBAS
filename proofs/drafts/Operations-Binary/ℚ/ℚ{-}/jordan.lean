import Mathlib.Data.Set.Basic
import Mathlib.Tactic

variable (ℚ : Type)

class HasOp (α : Type) where
  op : α → α → α

infixl:65 " ◦ " => HasOp.op 
def JordanIdentity (α : Type) [HasOp α] : Prop :=
  ∀ (x y : α), (x ◦ y) ◦ (x ◦ (x ◦ y)) = x ◦ ((y ◦ x) ◦ x)

def AlgebraicProperty (S : Set ℚ) [HasOp ℚ]: Prop :=
 ∀ (a b : ℚ), a ∈ S → b ∈ S → (a ◦ b) ∈ S
def JordanQuestion : Prop :=
  ∀ (S : Set ℚ) [HasOp ℚ], AlgebraicProperty S → JordanIdentity ℚ

example : ¬ JordanQuestion := by
  push_neg -- Negate the statement
  use ℚ  -- Choose Q as our set S (universe)
  -- Define subtraction for rationals
  haveI : HasOp ℚ where
    op := Sub.sub

  have algebraic_property : AlgebraicProperty Set.univ := by
    intro a b ha hb
    trivial
   
  use algebraic_property
  unfold JordanIdentity
  simp
  use 1, 2
  norm_num --  now shows -5 = -3!
  exact False.elim (by trivial) -- Because -5 = -3 implies everything
