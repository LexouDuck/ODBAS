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

@[simp] lemma Sedenion.add_apply (a b : Sedenion) (i : Fin 16) : (a + b) i = a i + b i := rfl
@[simp] lemma Sedenion.zero_apply (i : Fin 16) : (0 : Sedenion) i = 0 := rfl
@[simp] lemma Sedenion.neg_apply (a : Sedenion) (i : Fin 16) : (-a) i = -(a i) := rfl
@[simp] lemma Sedenion.sub_apply (a b : Sedenion) (i : Fin 16) : (a - b) i = a i - b i := by
  simp [Sub.sub, Add.add, Neg.neg, sub_eq_add_neg]

def Sedenion.fromReal (r : ℝ) : Sedenion := fun _ => r

def s_one   : Sedenion := Sedenion.fromReal 1
def s_zero  : Sedenion := 0

/-
Idempotent Property for Subtraction:
An operation `*` is idempotent if a * a = a for all a.
For subtraction, we check if a - a = a for all a ∈ 𝕊.
-/
def subtraction_is_idempotent_prop (a : Sedenion) : Prop :=
  a - a = a

-- We claim this property is NOT universally true for all Sedenions.
-- It only holds if a = 0.
theorem subtraction_is_not_idempotent_for_sedenions :
  ¬ (∀ (a : Sedenion), subtraction_is_idempotent_prop a) :=
by
  intro h_all_idempotent -- Assume for contradiction that subtraction is always idempotent

  -- Let a = s_one (Sedenion from 1, which is non-zero)
  -- Then a - a = s_one - s_one = s_zero.
  -- The property would require s_zero = s_one.
  -- This is false.

  let a_ex := s_one -- Our non-zero Sedenion

  have specific_case : subtraction_is_idempotent_prop a_ex :=
    h_all_idempotent a_ex

  unfold subtraction_is_idempotent_prop at specific_case
  -- `specific_case` is now `a_ex - a_ex = a_ex`

  have lhs_eval : a_ex - a_ex = s_zero := by
    exact sub_self a_ex -- Lemma from AddGroup


  rw [lhs_eval] at specific_case
  -- `specific_case` is now `s_zero = a_ex`, which is `s_zero = s_one`
  have s_zero_neq_s_one : s_zero ≠ s_one := by
    intro h_eq -- Assume s_zero = s_one
    -- If they are equal, their components must be equal. Pick any component, e.g., index 0.
    let i₀ : Fin 16 := 0
    have comp_eq : s_zero i₀ = s_one i₀ := congr_fun h_eq i₀
    simp [s_zero, s_one, Sedenion.fromReal, Sedenion.zero_apply] at comp_eq -- This simplifies to 0 = 1
    linarith -- `linarith` can derive a contradiction from 0 = 1

  -- `s_zero = s_one` (specific_case) but we know `s_zero ≠ s_one`. Contradiction.
  exact s_zero_neq_s_one specific_case
theorem sedenion_subtraction_idempotent_iff_zero (a : Sedenion) :
  subtraction_is_idempotent_prop a ↔ a = s_zero :=
by
  unfold subtraction_is_idempotent_prop
  -- We want to show (a - a = a) ↔ (a = 0)
  rw [sub_self a] -- Replace a - a with 0
  -- Now the goal is (0 = a) ↔ (a = 0)
  exact eq_comm -- 0 = a ↔ a = 0 is true by symmetry of equality
