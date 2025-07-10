import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.Group.Defs

variables {F : Type*} [Field F]

def sub_op (a b : F) : F := a - b

theorem sub_neg_comm (a b : F) : sub_op a b = - (sub_op b a) := by
  -- unfold the definition of sub_op
  unfold sub_op
  -- rewrite subtraction as addition of additive inverse
  rw [sub_eq_add_neg]
  -- rewrite negation of subtraction
  rw [neg_sub]
  -- simplify double negation
  simp only [neg_neg]
