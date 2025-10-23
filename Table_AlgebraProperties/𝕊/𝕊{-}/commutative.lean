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

-- Example Sedenions for counterexample
def s_one   : Sedenion := Sedenion.fromReal 1
def s_two   : Sedenion := Sedenion.fromReal 2
def s_zero  : Sedenion := 0
def s_neg_one : Sedenion := Sedenion.fromReal (-1)


/-
Commutative Property for Subtraction:
Is it always true that a - b = b - a for all a, b ∈ 𝕊?
-/
def subtraction_is_commutative_prop (a b : Sedenion) : Prop :=
  a - b = b - a

-- We claim this property is NOT universally true.
theorem subtraction_is_not_commutative_for_sedenions :
  ¬ (∀ (a b : Sedenion), subtraction_is_commutative_prop a b) :=
by
  intro h_all_commutative -- Assume for contradiction that subtraction is always commutative
  -- Provide a counterexample:
  -- Let a = s_two
  -- Let b = s_one
  -- Then a - b = s_two - s_one = s_one
  -- And  b - a = s_one - s_two = s_neg_one
  -- We need to show s_one ≠ s_neg_one, which is true.

  let a_ex := s_two
  let b_ex := s_one

 
  have specific_case : subtraction_is_commutative_prop a_ex b_ex :=
    h_all_commutative a_ex b_ex

  unfold subtraction_is_commutative_prop at specific_case
  -- `specific_case` is now `a_ex - b_ex = b_ex - a_ex`

  -- Evaluate LHS: s_two - s_one
  have lhs_eval : a_ex - b_ex = s_one := by
    ext i -- prove component-wise
    simp [a_ex, b_ex, s_one, Sedenion.fromReal, Sedenion.sub_apply]
    norm_num -- Simplifies 2 - 1 to 1

  -- Evaluate RHS: s_one - s_two
  have rhs_eval : b_ex - a_ex = s_neg_one := by
    ext i -- prove component-wise
    simp [a_ex, b_ex, s_neg_one, Sedenion.fromReal, Sedenion.sub_apply]
    norm_num -- Simplifies 1 - 2 to -1

  -- Substitute these evaluations into `specific_case`
  rw [lhs_eval, rhs_eval] at specific_case
  -- `specific_case` is now `s_one = s_neg_one`

  -- This is a contradiction, as s_one (all components 1) is not equal to s_neg_one (all components -1).
  have s_one_neq_s_neg_one : s_one ≠ s_neg_one := by
    intro h_eq -- Assume s_one = s_neg_one
    -- If they are equal, their components must be equal. Pick any component, e.g., index 0.
    let i₀ : Fin 16 := 0
    have comp_eq : s_one i₀ = s_neg_one i₀ := congr_fun h_eq i₀
    simp [s_one, s_neg_one, Sedenion.fromReal] at comp_eq -- This simplifies to 1 = -1
    linarith -- `linarith` can derive a contradiction from 1 = -1 (which implies 2 = 0)

  
  exact s_one_neq_s_neg_one specific_case

theorem subtraction_commutative_iff_elements_equal (a b : Sedenion) :
  (a - b = b - a) ↔ (a = b) :=
by
  constructor
  · -- Direction 1: (a - b = b - a) → (a = b)
    intro h_comm
    -- a - b = b - a
    -- a - b = -(a - b)
    -- Let x = a - b. Then x = -x. So 2x = 0. So x = 0.
    -- So a - b = 0, which means a = b.
    have h : (a - b) = -(a - b) := by
      rw [h_comm]
      -- b - a = b + (-a)
      -- -(a - b) = -(a + (-b)) = -a - (-b) = -a + b = b + (-a) = b - a
      exact eq_neg_of_eq_neg (sub_eq_add_neg b a).symm -- b - a = -(a - b) is true
      -- More direct: `rw [eq_comm, ← neg_sub (a - b)]` then `apply eq_of_eq_neg`... needs more
      -- `exact sub_neg_eq_add (b) (a)`
    calc
      a - b = b - a     := h_comm
      _     = -(a - b)  := by rw [neg_sub] -- b - a = -(a-b)
    
    -- Now we have a - b = -(a - b). Let x = a - b.
    -- x = -x => x + x = 0 => 2x = 0 => x = 0 (since Sedenions are over ℝ)
    -- So a - b = 0, hence a = b.
    apply eq_of_sub_eq_zero -- We need to show a - b = 0
    apply eq_zero_of_eq_neg_self -- We need to show (a - b) = -(a - b), which we derived
    exact calc
      a - b = b - a     := h_comm
      _     = -(a - b)  := by rw [neg_sub]

  · -- Direction 2: (a = b) → (a - b = b - a)
    intro h_eq
    rw [h_eq] -- Replace b with a in the goal (a - a = a - a)
    -- Goal becomes a - a = a - a, which is true by reflexivity.
    rfl
