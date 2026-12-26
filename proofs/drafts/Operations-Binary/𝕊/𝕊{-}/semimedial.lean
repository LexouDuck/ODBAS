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

/-
Semimedial Property for Subtraction:
1. Left Semimedial Law:  (x - x) - (y - z) = (x - y) - (x - z)
2. Right Semimedial Law: (x - y) - (z - z) = (x - z) - (y - z)
Using a,b,c for x,y,z:
1. (a - a) - (b - c) = (a - b) - (a - c)
2. (a - b) - (c - c) = (a - c) - (b - c)
-/

def subtraction_is_left_semimedial_prop (a b c : Sedenion) : Prop :=
  (a - a) - (b - c) = (a - b) - (a - c)
def subtraction_is_right_semimedial_prop (a b c : Sedenion) : Prop :=
  (a - b) - (c - c) = (a - c) - (b - c)

theorem subtraction_is_left_semimedial_for_sedenions :
  ∀ (a b c : Sedenion), subtraction_is_left_semimedial_prop a b c :=
by
  intros a b c -- For any Sedenions a, b, c
  unfold subtraction_is_left_semimedial_prop
  -- LHS: (a - a) - (b - c) = 0 - (b - c) = -(b - c) = c - b
  -- RHS: (a - b) - (a - c) = (a + -b) - (a + -c) = (a + -b) + -(a + -c)
  --                        = a + -b + (-a + c) = (a + -a) + (-b + c) = 0 + (-b + c) = -b + c = c - b
  -- Both sides simplify to c - b.
  -- The `abel` tactic is designed for proving equalities in abelian groups.
  abel

theorem subtraction_is_right_semimedial_for_sedenions :
  ∀ (a b c : Sedenion), subtraction_is_right_semimedial_prop a b c :=
by
  intros a b c -- For any Sedenions a, b, c
  unfold subtraction_is_right_semimedial_prop
  -- LHS: (a - b) - (c - c) = (a - b) - 0 = a - b
  -- RHS: (a - c) - (b - c) = (a + -c) - (b + -c) = (a + -c) + -(b + -c)
  --                        = a + -c + (-b + c) = a + (-c + c) + -b = a + 0 + -b = a + -b = a - b
  -- Both sides simplify to a - b.
  abel
