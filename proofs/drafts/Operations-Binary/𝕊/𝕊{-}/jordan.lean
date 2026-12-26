import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.Group.Defs
import Mathlib.Tactic.Abel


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

def subtraction_satisfies_jordan_identity_form (a b : Sedenion) : Prop :=
  (a - b) - (a - a) = a - (b - (a - a))
theorem subtraction_satisfies_jordan_identity_form_for_sedenions :
  ∀ (a b : Sedenion), subtraction_satisfies_jordan_identity_form a b :=
by
  intros a b -- For any Sedenions a, b
  unfold subtraction_satisfies_jordan_identity_form
  -- LHS: (a - b) - (a - a)
  -- Since a - a = 0: (a - b) - 0
  -- Since X - 0 = X: a - b
  
  -- RHS: a - (b - (a - a))
  -- Since a - a = 0: a - (b - 0)
  -- Since X - 0 = X: a - b
  
