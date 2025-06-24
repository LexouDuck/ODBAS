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

def Sedenion.fromReal (r : ℝ) : Sedenion := fun _ => r
def s_zero  : Sedenion := 0
def s_one   : Sedenion := Sedenion.fromReal 1
def s_two   : Sedenion := Sedenion.fromReal 2
def s_neg_one : Sedenion := Sedenion.fromReal (-1)

/-
Alternative Property for Subtraction:
1. Left Alternative Law:  (a - a) - b = a - (a - b)
2. Right Alternative Law: a - (b - b) = (a - b) - b
-/

def subtraction_is_left_alternative_prop (a b : Sedenion) : Prop :=
  (a - a) - b = a - (a - b)

def subtraction_is_right_alternative_prop (a b : Sedenion) : Prop :=
  a - (b - b) = (a - b) - b

theorem subtraction_is_not_left_alternative :
  ¬ (∀ (a b : Sedenion), subtraction_is_left_alternative_prop a b) :=
by
  intro h_all -- Assume it holds for all
  -- Counterexample: a=s_one (or any 'a'), b=s_one (any non-zero 'b')
  -- LHS: (a - a) - b = 0 - b = -b. If b=s_one, LHS = s_neg_one.
  -- RHS: a - (a - b). If a=s_one, b=s_one, RHS = s_one - (s_one - s_one) = s_one - 0 = s_one.
  -- Since s_neg_one ≠ s_one, this is a counterexample.
  let a_ex := s_one -- The choice of 'a' doesn't really matter for the contradiction as long as 'b' is non-zero
  let b_ex := s_one
  
  have specific_case : subtraction_is_left_alternative_prop a_ex b_ex := h_all a_ex b_ex
  unfold subtraction_is_left_alternative_prop at specific_case
  
  have lhs_eval : (a_ex - a_ex) - b_ex = s_neg_one := by
    simp [sub_self, zero_sub, a_ex, b_ex, s_neg_one] 
    -- ext i; simp [Sedenion.fromReal]; norm_num -- (1 - 1) - 1 = -1
  
  have rhs_eval : a_ex - (a_ex - b_ex) = s_one := by
    simp [sub_self, sub_zero, a_ex, b_ex, s_one]
    -- ext i; simp [Sedenion.fromReal]; norm_num -- 1 - (1 - 1) = 1

  rw [lhs_eval, rhs_eval] at specific_case -- s_neg_one = s_one
  
  have s_neg_one_neq_s_one : s_neg_one ≠ s_one := by
    intro h_eq; let i₀ : Fin 16 := 0; have : s_neg_one i₀ = s_one i₀ := congr_fun h_eq i₀
    simp [Sedenion.fromReal] at this; linarith -- -1 = 1 contradiction
  
  exact s_neg_one_neq_s_one specific_case

-- Theorem: Subtraction is NOT generally right alternative for Sedenions.
theorem subtraction_is_not_right_alternative :
  ¬ (∀ (a b : Sedenion), subtraction_is_right_alternative_prop a b) :=
by
  intro h_all -- Assume it holds for all
  -- Counterexample: a=s_one (or any 'a'), b=s_one (any non-zero 'b')
  -- LHS: a - (b - b) = a - 0 = a. If a=s_one, LHS = s_one.
  -- RHS: (a - b) - b. If a=s_one, b=s_one, RHS = (s_one - s_one) - s_one = 0 - s_one = s_neg_one.
  -- Since s_one ≠ s_neg_one, this is a counterexample.
  let a_ex := s_one
  let b_ex := s_one
  
  have specific_case : subtraction_is_right_alternative_prop a_ex b_ex := h_all a_ex b_ex
  unfold subtraction_is_right_alternative_prop at specific_case
  
  have lhs_eval : a_ex - (b_ex - b_ex) = s_one := by
    simp [sub_self, sub_zero, a_ex, b_ex, s_one]
    -- ext i; simp [Sedenion.fromReal]; norm_num -- 1 - (1 - 1) = 1
    
  have rhs_eval : (a_ex - b_ex) - b_ex = s_neg_one := by
    simp [sub_self, zero_sub, a_ex, b_ex, s_neg_one]
    -- ext i; simp [Sedenion.fromReal]; norm_num -- (1 - 1) - 1 = -1
    
  rw [lhs_eval, rhs_eval] at specific_case -- s_one = s_neg_one
  
  have s_one_neq_s_neg_one : s_one ≠ s_neg_one := by -- Same as above
    intro h_eq; let i₀ : Fin 16 := 0; have : s_one i₀ = s_neg_one i₀ := congr_fun h_eq i₀
    simp [Sedenion.fromReal] at this; linarith
    
  exact s_one_neq_s_neg_one specific_case

theorem subtraction_left_alternative_iff (a b : Sedenion) :
  ((a - a) - b = a - (a - b)) ↔ (b = s_zero) :=
by
  simp [sub_self, zero_sub, sub_eq_add_neg, neg_add_rev, neg_neg, add_assoc, add_left_neg, zero_add]
  -- LHS: (a-a)-b = 0-b = -b
  -- RHS: a-(a-b) = a-(a+(-b)) = a+(-(a+(-b))) = a+(-a+-(-b)) = a+(-a+b) = (a+-a)+b = 0+b = b
  -- So, -b = b  iff  2b = 0 iff b = 0
  exact eq_zero_iff_eq_neg_self.symm -- b = 0 ↔ -b = b

theorem subtraction_right_alternative_iff (a b : Sedenion) :
  (a - (b - b) = (a - b) - b) ↔ (b = s_zero) :=
by
  simp [sub_self, sub_zero, sub_eq_add_neg, add_assoc]
  -- LHS: a-(b-b) = a-0 = a
  -- RHS: (a-b)-b = (a+(-b))+(-b) = a+(-b+-b) = a+(-(b+b)) = a-(b+b)
  -- So, a = a-(b+b)
  -- This implies 0 = -(b+b) by add_left_cancel a
  -- So b+b = 0, which means b=0.
  constructor
  · intro h
    rw [← add_left_cancel_iff a] at h -- If a = a - X, then 0 = -X.
    apply eq_zero_of_neg_eq_zero h
  · intro h_b_is_zero
    rw [h_b_is_zero]
    simp [sub_zero] -- a - 0 = (a - 0) - 0 => a = a - 0 => a = a
