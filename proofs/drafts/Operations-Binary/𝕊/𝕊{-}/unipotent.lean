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

def Sedenion.fromReal (r : ℝ) : Sedenion := fun _ => r
def s_zero  : Sedenion := 0


def is_subtraction_nilpotent (x : Sedenion) : Prop :=
  ∃ (k : ℕ), k ≥ 1 ∧
    match k with
    | 0 => False -- k must be >= 1
    | 1 => x = s_zero
    | 2 => x - x = s_zero
    | _ + 3 => ((x - x) - x) = s_zero 
      

-- Simpler: An element x is "nilpotent under subtraction (order 2)" if x - x = 0.
def is_nilpotent_order_two_sub (x : Sedenion) : Prop :=
  x - x = s_zero

theorem all_sedenions_are_nilpotent_order_two_sub (x : Sedenion) :
  is_nilpotent_order_two_sub x :=
by
  unfold is_nilpotent_order_two_sub
  exact sub_self x -- from AddGroup, a - a = 0

/-
Define "is_unipotent_under_subtraction" for an element `a`.
It means `a - e_sub` is "nilpotent under subtraction", where `e_sub` is the identity for subtraction.
We use `e_sub = s_zero` (right identity).
So, `a` is unipotent if `a - s_zero` (which is `a`) is "nilpotent under subtraction".
-/
def is_unipotent_under_subtraction (a : Sedenion) : Prop :=
  is_nilpotent_order_two_sub (a - s_zero) -- or more generally, is_subtraction_nilpotent (a - s_zero)

theorem all_sedenions_are_unipotent_under_subtraction :
  ∀ (a : Sedenion), is_unipotent_under_subtraction a :=
by
  intro a
  unfold is_unipotent_under_subtraction
  -- We need to show is_nilpotent_order_two_sub (a - s_zero)
  -- We know a - s_zero = a (property of right identity)
  have a_sub_zero_eq_a : a - s_zero = a := by
    rw [sub_eq_add_neg, neg_zero, add_zero] -- from AddGroup
    -- Or more simply: ext i; simp; exact sub_zero (a i)
  rw [a_sub_zero_eq_a]
  -- Now we need to show is_nilpotent_order_two_sub a
  exact all_sedenions_are_nilpotent_order_two_sub a
