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
def s_three : Sedenion := Sedenion.fromReal 3

/-
Autodistributive Property for Subtraction:
1. Left Autodistributivity:  a - (b - c) = (a - b) - (a - c)
2. Right Autodistributivity: (a - b) - c = (a - c) - (b - c)
-/

-- Definition: Subtraction is left autodistributive
def subtraction_is_left_autodistributive_prop (a b c : Sedenion) : Prop :=
  a - (b - c) = (a - b) - (a - c)

-- Definition: Subtraction is right autodistributive
def subtraction_is_right_autodistributive_prop (a b c : Sedenion) : Prop :=
  (a - b) - c = (a - c) - (b - c)

theorem subtraction_is_not_left_autodistributive :
  ¬ (∀ (a b c : Sedenion), subtraction_is_left_autodistributive_prop a b c) :=
by
  intro h_all -- Assume it holds for all
  -- Counterexample: a=1, b=2, c=3 (using Sedenions from reals)
  -- LHS: a - (b - c) = 1 - (2 - 3) = 1 - (-1) = 2
  -- RHS: (a - b) - (a - c) = (1 - 2) - (1 - 3) = (-1) - (-2) = -1 + 2 = 1
  -- Since 2 ≠ 1, this is a counterexample.
  let a_ex := s_one
  let b_ex := s_two
  let c_ex := s_three
  
  have specific_case : subtraction_is_left_autodistributive_prop a_ex b_ex c_ex := h_all a_ex b_ex c_ex
  unfold subtraction_is_left_autodistributive_prop at specific_case
  
  have lhs_eval : a_ex - (b_ex - c_ex) = s_two := by
    ext i; simp [Sedenion.fromReal]; norm_num -- 1 - (2 - 3) = 1 - (-1) = 2
  
  have rhs_eval : (a_ex - b_ex) - (a_ex - c_ex) = s_one := by
    ext i; simp [Sedenion.fromReal]; norm_num -- (1 - 2) - (1 - 3) = (-1) - (-2) = 1
    
  rw [lhs_eval, rhs_eval] at specific_case -- s_two = s_one
  
  have s_two_neq_s_one : s_two ≠ s_one := by
    intro h_eq; let i₀ : Fin 16 := 0; have : s_two i₀ = s_one i₀ := congr_fun h_eq i₀
    simp [Sedenion.fromReal] at this; linarith -- 2 = 1 contradiction
  
  exact s_two_neq_s_one specific_case

-- Theorem: Subtraction is NOT generally right autodistributive for Sedenions.
theorem subtraction_is_not_right_autodistributive :
  ¬ (∀ (a b c : Sedenion), subtraction_is_right_autodistributive_prop a b c) :=
by
  intro h_all -- Assume it holds for all
  -- Counterexample: a=3, b=2, c=1 (using Sedenions from reals)
  -- LHS: (a - b) - c = (3 - 2) - 1 = 1 - 1 = 0
  -- RHS: (a - c) - (b - c) = (3 - 1) - (2 - 1) = 2 - 1 = 1
  -- Since 0 ≠ 1, this is a counterexample.
  let a_ex := s_three
  let b_ex := s_two
  let c_ex := s_one
  
  have specific_case : subtraction_is_right_autodistributive_prop a_ex b_ex c_ex := h_all a_ex b_ex c_ex
  unfold subtraction_is_right_autodistributive_prop at specific_case
  
  have lhs_eval : (a_ex - b_ex) - c_ex = s_zero := by
    ext i; simp [Sedenion.fromReal]; norm_num -- (3 - 2) - 1 = 0
    
  have rhs_eval : (a_ex - c_ex) - (b_ex - c_ex) = s_one := by
    ext i; simp [Sedenion.fromReal]; norm_num -- (3 - 1) - (2 - 1) = 1
    
  rw [lhs_eval, rhs_eval] at specific_case -- s_zero = s_one
  
  have s_zero_neq_s_one : s_zero ≠ s_one := by
    intro h_eq; let i₀ : Fin 16 := 0; have : s_zero i₀ = s_one i₀ := congr_fun h_eq i₀
    simp [Sedenion.fromReal] at this; linarith -- 0 = 1 contradiction
    
  exact s_zero_neq_s_one specific_case


theorem subtraction_left_autodistributive_iff (a b c : Sedenion) :
  (a - (b - c) = (a - b) - (a - c)) ↔ (a = s_zero) :=
by
  simp [sub_eq_add_neg, neg_add_rev, add_assoc, add_comm, add_left_comm, add_left_cancel_iff, eq_comm]
  -- simp [sub_eq_add_neg]
  -- -- LHS: a - (b - c) = a + (-(b + -c)) = a + (-b + c)
  -- -- RHS: (a - b) - (a - c) = (a + -b) + (-(a + -c)) = a + -b + (-a + c)
  -- --      = (a + -a) + (-b + c) = 0 + (-b + c) = -b + c
  -- -- So, a + (-b + c) = -b + c
  -- -- By add_right_cancel (for -b+c), we get a = 0.
  -- The `abel` tactic should be able to prove `a - (b - c) = a + (-b + c)` and `(a - b) - (a - c) = -b + c`
  calc
    a - (b - c) = a + (-b + c) := by abel
    _ = (a + -b) - (a + -c)   := by abel -- This is checking `a + (-b+c) = (-b+c)` iff `a=0`
  -- Let's use the derived forms:
  -- LHS = a - b + c
  -- RHS = c - b
  have lhs_eq : a - (b - c) = (a - b) + c := by abel
  have rhs_eq : (a - b) - (a - c) = c - b := by abel
  rw [lhs_eq, rhs_eq]
  -- (a - b) + c = c - b  is equivalent to (a - b) + c = c + (-b)
  -- By add_right_cancel_iff for c, this is a - b = -b
  -- By add_right_cancel_iff for -b, this is a = 0
  constructor
  · intro h
    rw [← add_right_cancel_iff c, ← add_right_cancel_iff (-b)] at h
    exact h
  · intro h_a_eq_zero
    rw [h_a_eq_zero]
    abel -- 0 - (b - c) = (0 - b) - (0 - c)  =>  -(b-c) = -b - (-c) => -b+c = -b+c


theorem subtraction_right_autodistributive_iff (a b c : Sedenion) :
  ((a - b) - c = (a - c) - (b - c)) ↔ (c = s_zero) :=
by
  -- LHS = a - b - c
  -- RHS = a - b
  have lhs_eq : (a - b) - c = (a - b) - c := by rfl -- tautology
  have rhs_eq : (a - c) - (b - c) = a - b := by abel
  rw [rhs_eq]
  -- (a - b) - c = a - b
  -- (a - b) + (-c) = a - b
  -- By add_left_cancel_iff for (a-b), this means -c = 0, so c = 0
  constructor
  · intro h
    rw [← add_left_cancel_iff (a-b)] at h
    apply eq_zero_of_neg_eq_zero h
  · intro h_c_eq_zero
    rw [h_c_eq_zero]
    simp [sub_zero] -- (a-b)-0 = a-0 - (b-0) => a-b = a-b
