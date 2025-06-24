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
Medial Property for Subtraction:
Is it always true that (a - b) - (c - d) = (a - c) - (b - d)
for all a, b, c, d ∈ 𝕊?
(Using a,b,c,d for w,x,y,z in the standard definition (w*x)*(y*z) = (w*y)*(x*z))
-/

-- Definition: Subtraction satisfies the Medial Law
def subtraction_is_medial_prop (a b c d : Sedenion) : Prop :=
  (a - b) - (c - d) = (a - c) - (b - d)

-- Theorem: Subtraction IS medial for Sedenions.
theorem subtraction_is_medial_for_sedenions :
  ∀ (a b c d : Sedenion), subtraction_is_medial_prop a b c d :=
by
  intros a b c d -- For any Sedenions a, b, c, d
  unfold subtraction_is_medial_prop
  -- LHS: (a - b) - (c - d) = (a + -b) + -(c + -d)
  --                        = a + -b + (-c + d)
  --                        = a - b - c + d
  -- RHS: (a - c) - (b - d) = (a + -c) + -(b + -d)
  --                        = a + -c + (-b + d)
  --                        = a - c - b + d
  -- Since addition is commutative, a - b - c + d = a - c - b + d.

  abel
