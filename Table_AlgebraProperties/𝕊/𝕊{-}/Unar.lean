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

def subtraction_has_unar_prop (a : Sedenion) : Prop :=
  s_zero - a = -a

theorem subtraction_has_unar_prop_for_all_sedenions :
  ∀ (a : Sedenion), subtraction_has_unar_prop a :=
by
  intro a -- For any Sedenion a
  unfold subtraction_has_unar_prop
  -- The goal is to prove s_zero - a = -a
  -- This is a standard lemma in additive groups, often called `zero_sub`.
  exact zero_sub a -- `zero_sub a` proves `0 - a = -a`.


theorem subtraction_has_unar_prop_for_all_sedenions_expanded :
  ∀ (a : Sedenion), subtraction_has_unar_prop a :=
by
  intro a
  unfold subtraction_has_unar_prop
  -- s_zero - a = s_zero + (-a) by definition of subtraction
  rw [sub_eq_add_neg]
  -- s_zero + (-a) = -a by property of additive identity (zero_add)
  rw [zero_add]
 
