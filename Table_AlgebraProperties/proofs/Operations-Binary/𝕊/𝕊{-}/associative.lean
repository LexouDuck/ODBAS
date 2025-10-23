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
def s_two   : Sedenion := Sedenion.fromReal 2
def s_three : Sedenion := Sedenion.fromReal 3
def s_zero  : Sedenion := 0

/-
Associative Property for Subtraction:
Is it always true that (a - b) - c = a - (b - c) for all a, b, c ∈ 𝕊?
-/
def subtraction_is_associative_prop (a b c : Sedenion) : Prop :=
  (a - b) - c = a - (b - c)

theorem subtraction_is_not_associative_for_sedenions :
  ¬ (∀ (a b c : Sedenion), subtraction_is_associative_prop a b c) :=
by
  intro h_all_associative 
  -- Provide a counterexample:
  -- Let a = s_three (Sedenion from 3)
  -- Let b = s_two   (Sedenion from 2)
  -- Let c = s_one   (Sedenion from 1)
  -- Then (a - b) - c = (s_three - s_two) - s_one = s_one - s_one = s_zero
  -- And  a - (b - c) = s_three - (s_two - s_one) = s_three - s_one = s_two
  -- We need to show s_zero ≠ s_two (i.e., 0 ≠ 2 component-wise), which is true.

  let a_ex := s_three
  let b_ex := s_two
  let c_ex := s_one

  -- By our assumption, it must hold for these specific values:
  have specific_case : subtraction_is_associative_prop a_ex b_ex c_ex :=
    h_all_associative a_ex b_ex c_ex

  unfold subtraction_is_associative_prop at specific_case
  -- `specific_case` is now `(a_ex - b_ex) - c_ex = a_ex - (b_ex - c_ex)`

  -- Evaluate LHS: (s_three - s_two) - s_one
  have lhs_eval : (a_ex - b_ex) - c_ex = s_zero := by
    ext i -- prove component-wise
    simp [a_ex, b_ex, c_ex, s_zero, Sedenion.fromReal, Sedenion.sub_apply, Sedenion.zero_apply]
    norm_num -- Simplifies (3 - 2) - 1 to 0

  -- Evaluate RHS: s_three - (s_two - s_one)
  have rhs_eval : a_ex - (b_ex - c_ex) = s_two := by
    ext i -- prove component-wise
    simp [a_ex, b_ex, c_ex, s_two, Sedenion.fromReal, Sedenion.sub_apply]
    norm_num -- Simplifies 3 - (2 - 1) to 2

  -- Substitute these evaluations into `specific_case`
  rw [lhs_eval, rhs_eval] at specific_case
  -- `specific_case` is now `s_zero = s_two`

  -- This is a contradiction, as s_zero (all components 0) is not equal to s_two (all components 2).
  have s_zero_neq_s_two : s_zero ≠ s_two := by
    intro h_eq -- Assume s_zero = s_two
    -- If they are equal, their components must be equal. Pick any component, e.g., index 0.
    let i₀ : Fin 16 := 0
    have comp_eq : s_zero i₀ = s_two i₀ := congr_fun h_eq i₀
    simp [s_zero, s_two, Sedenion.fromReal, Sedenion.zero_apply] at comp_eq -- This simplifies to 0 = 2
    linarith -- `linarith` can derive a contradiction from 0 = 2

  -- We have derived `s_zero = s_two` (specific_case) but we know `s_zero ≠ s_two`. Contradiction.
  exact s_zero_neq_s_two specific_case

example : ¬ subtraction_is_associative_prop s_three s_two s_one := by
  intro h_assoc -- Assume (s_three - s_two) - s_one = s_three - (s_two - s_one)
  unfold subtraction_is_associative_prop at h_assoc
  
  have lhs_is_zero : (s_three - s_two) - s_one = s_zero := by
    ext i; simp [Sedenion.fromReal]; norm_num
  
  have rhs_is_two : s_three - (s_two - s_one) = s_two := by
    ext i; simp [Sedenion.fromReal]; norm_num
    
  rw [lhs_is_zero, rhs_is_two] at h_assoc -- Now h_assoc is s_zero = s_two
  
  have s_zero_neq_s_two : s_zero ≠ s_two := by
    intro h_eq
    let i₀ : Fin 16 := 0
    have : s_zero i₀ = s_two i₀ := congr_fun h_eq i₀
    simp [Sedenion.fromReal] at this -- 0 = 2
    linarith
  exact s_zero_neq_s_two h_assoc
