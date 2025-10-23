import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.Group.Defs 


abbrev Sedenion := Fin 16 → ℝ

instance : Add Sedenion := ⟨fun a b i => a i + b i⟩
instance : Zero Sedenion := ⟨fun _ => 0⟩
instance : Neg Sedenion := ⟨fun a i => - (a i)⟩
instance : Sub Sedenion := ⟨fun a b => a + (-b)⟩

instance : AddCommGroup Sedenion where
  add_assoc := by intros a b c; ext i; simp; exact add_assoc (a i) (b i) (c i)
  zero_add := by intros a; ext i; simp; exact zero_add (a i)
  add_zero := by intros a; ext i; simp; exact add_zero (a i)
  add_comm := by intros a b; ext i; simp; exact add_comm (a i) (b i)
  add_left_neg := by intros a; ext i; simp; exact add_left_neg (a i)
  nsmul := nsmulRec
  zsmul := zsmulRec

@[simp] lemma Sedenion.sub_apply (a b : Sedenion) (i : Fin 16) : (a - b) i = a i - b i := by
  simp [Sub.sub, Add.add, Neg.neg, sub_eq_add_neg]

def s_zero  : Sedenion := 0

/-
Zeropotent Property for Subtraction:
Based on analogy:
Idempotent: a * a = a
Nilpotent:  a^n = 0
Zeropotent: a * a = 0 (element operated with itself yields zero)

For subtraction, we check if a - a = 0 for all a ∈ 𝕊.
-/
def subtraction_is_zeropotent_prop (a : Sedenion) : Prop :=
  a - a = s_zero

-- Theorem: Subtraction is "zeropotent" for all Sedenions.
-- (i.e., every Sedenion 'a' satisfies a - a = 0).
theorem subtraction_is_zeropotent_for_all_sedenions :
  ∀ (a : Sedenion), subtraction_is_zeropotent_prop a :=
by
  intro a -- For any Sedenion a
  unfold subtraction_is_zeropotent_prop
  -- The goal is to prove a - a = s_zero
  exact sub_self a -- This lemma from AddGroup states a - a = 0
