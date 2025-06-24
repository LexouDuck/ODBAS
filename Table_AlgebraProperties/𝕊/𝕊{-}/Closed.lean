import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum 
import Mathlib.Algebra.Group.Defs 


abbrev Sedenion := Fin 16 → ℝ

-- Define addition, zero, negation, and subtraction for our Sedenion type
instance : Add Sedenion := ⟨fun a b i => a i + b i⟩
instance : Zero Sedenion := ⟨fun _ => 0⟩
instance : Neg Sedenion := ⟨fun a i => - (a i)⟩
instance : Sub Sedenion := ⟨fun a b => a + (-b)⟩ -- a - b = a + (-b)


@[simp] lemma Sedenion.add_apply (a b : Sedenion) (i : Fin 16) : (a + b) i = a i + b i := rfl
@[simp] lemma Sedenion.zero_apply (i : Fin 16) : (0 : Sedenion) i = 0 := rfl
@[simp] lemma Sedenion.neg_apply (a : Sedenion) (i : Fin 16) : (-a) i = -(a i) := rfl
@[simp] lemma Sedenion.sub_apply (a b : Sedenion) (i : Fin 16) : (a - b) i = a i - b i := by
  simp [Sub.sub, Add.add, Neg.neg] -- unfolds definitions

def Sedenion.fromReal (r : ℝ) : Sedenion := fun _ => r

-- Example Sedenions
def s_one : Sedenion := Sedenion.fromReal 1
def s_two : Sedenion := Sedenion.fromReal 2
def s_three : Sedenion := Sedenion.fromReal 3
def s_zero : Sedenion := 0 -- Uses the Zero instance



/-
Property 1: (a - b) - b = a - (b - b) for all a, b ∈ 𝕊
This translates to: is `prop1` always true?
-/
def prop1 (a b : Sedenion) : Prop := (a - b) - b = a - (b - b)


theorem prop1_is_false : ¬ (∀ (a b : Sedenion), prop1 a b) :=
by
  intro h_all -- Assume it's true for all a, b
  -- Let's pick a = s_one and b = s_one
  let a_ex := s_one
  let b_ex := s_one
  have specific_case : prop1 a_ex b_ex := h_all a_ex b_ex
  unfold prop1 at specific_case
  -- (s_one - s_one) - s_one = s_one - (s_one - s_one)
  -- (0) - s_one = s_one - (0)
  -- -s_one = s_one
  -- This is false if s_one is not zero.
  -- To show two Sedenions are not equal, we need to show they differ at some component.
  have lhs_eval : (a_ex - b_ex) - b_ex = (Sedenion.fromReal 0) - s_one := by
    simp [a_ex, b_ex, s_one, Sedenion.fromReal, sub_eq_add_neg]
    ext i
    simp
  have lhs_is_neg_s_one : (a_ex - b_ex) - b_ex = -s_one := by
    simp [lhs_eval, s_one, Sedenion.fromReal]
    ext i
    simp

  have rhs_eval : a_ex - (b_ex - b_ex) = s_one - (Sedenion.fromReal 0) := by
    simp [a_ex, b_ex, s_one, Sedenion.fromReal, sub_eq_add_neg]
    ext i
    simp
  have rhs_is_s_one : a_ex - (b_ex - b_ex) = s_one := by
    simp [rhs_eval, s_one, Sedenion.fromReal]
    ext i
    simp

  rw [lhs_is_neg_s_one, rhs_is_s_one] at specific_case
  -- Now specific_case is `-s_one = s_one`
  -- This means `0 = s_one + s_one` or `0 = 2 * s_one`
  -- which implies `s_one = 0`, a contradiction.
  have s_one_not_zero : s_one ≠ 0 := by
    intro h_eq_zero -- Assume s_one = 0
    -- If s_one = 0, then (s_one i) = 0 i for any i
    -- So (Sedenion.fromReal 1) i = (fun _ => 0) i
    -- So 1 = 0, which is a contradiction.
    let i₀ : Fin 16 := 0 -- pick an arbitrary index
    have : s_one i₀ = (0 : Sedenion) i₀ := by rw [h_eq_zero]
    simp [s_one, Sedenion.fromReal] at this
    linarith -- 1 = 0 is a contradiction
  
  -- If -s_one = s_one, then s_one + s_one = 0, so 2 * s_one = 0.
  -- This means for each component i, 2 * (s_one i) = 0, so s_one i = 0.
  -- This implies s_one = 0.
  have two_s_one_eq_zero : s_one + s_one = 0 := by
    calc
      s_one + s_one = s_one + (- (-s_one)) := by rw [neg_neg]
      _             = s_one + (-s_one)     := by rw [specific_case]
      _             = 0                    := by
                        ext i
                        simp [Sedenion.add_apply, Sedenion.neg_apply, Sedenion.zero_apply]
                        exact add_neg_self (s_one i)

  have s_one_eq_zero_from_double : s_one = 0 := by
    ext i
    have : (s_one + s_one) i = (0 : Sedenion) i := by rw[two_s_one_eq_zero]
    simp [Sedenion.add_apply, Sedenion.fromReal, Sedenion.zero_apply] at this -- (s_one i) + (s_one i) = 0 => 1 + 1 = 0 => 2 = 0
    linarith -- This derives a contradiction from 2=0 if s_one i is 1, or shows s_one i must be 0

  exact s_one_not_zero s_one_eq_zero_from_double

-- A more direct way using `example` and `simp` with specific values:
example : ¬ prop1 s_one s_one := by
  unfold prop1
  intro h_eq
  -- (s_one - s_one) - s_one = s_one - (s_one - s_one)
  -- (0) - s_one = s_one - (0)
  -- -s_one = s_one
  -- This implies s_one + s_one = 0
  have : s_one + s_one = 0 := by
    calc s_one + s_one
      _ = s_one + (- (-s_one)) := by rw[neg_neg]
      _ = s_one + (-s_one)     := by rw[h_eq]
      _ = (0 : Sedenion)       := by ext i; simp; apply add_neg_self
  -- s_one + s_one = 0 implies 2 * (s_one i) = 0 for each component i.
  -- Since s_one i = 1, this means 2 * 1 = 0, which is 2 = 0, a contradiction.
  let i₀ : Fin 16 := 0
  have : (s_one + s_one) i₀ = (0 : Sedenion) i₀ := by rw[this]
  simp [s_one, Sedenion.fromReal] at this -- simplifies to 1 + 1 = 0
  norm_num at this -- simplifies 1+1 to 2, so 2 = 0, false

/-
Property 2: (a - b) - c = a - (b - c) for all a, b, c ∈ 𝕊 (Associativity of Subtraction)
This translates to: is `prop2` always true?
-/
def prop2 (a b c : Sedenion) : Prop := (a - b) - c = a - (b - c)

-- We claim this is false. Let's provide a counterexample.
theorem prop2_is_false : ¬ (∀ (a b c : Sedenion), prop2 a b c) :=
by
  intro h_all -- Assume it's true for all a, b, c
  -- Let's pick a = s_three, b = s_two, c = s_one
  let a_ex := s_three
  let b_ex := s_two
  let c_ex := s_one
  have specific_case : prop2 a_ex b_ex c_ex := h_all a_ex b_ex c_ex
  unfold prop2 at specific_case
  -- LHS: (s_three - s_two) - s_one = s_one - s_one = 0
  -- RHS: s_three - (s_two - s_one) = s_three - s_one = s_two
  -- So, 0 = s_two
  -- This is false if s_two is not zero.

  have lhs_eval : (a_ex - b_ex) - c_ex = 0 := by
    ext i
    simp [a_ex, b_ex, c_ex, Sedenion.fromReal, Sedenion.sub_apply, Sedenion.zero_apply]
    norm_num -- (3-2)-1 = 0

  have rhs_eval : a_ex - (b_ex - c_ex) = s_two := by
    ext i
    simp [a_ex, b_ex, c_ex, s_two, Sedenion.fromReal, Sedenion.sub_apply]
    norm_num -- 3-(2-1) = 3-1 = 2

  rw [lhs_eval, rhs_eval] at specific_case
  -- Now specific_case is `0 = s_two`
  
  have s_two_not_zero : s_two ≠ 0 := by
    intro h_eq_zero
    let i₀ : Fin 16 := 0
    have : s_two i₀ = (0 : Sedenion) i₀ := by rw [h_eq_zero]
    simp [s_two, Sedenion.fromReal] at this -- 2 = 0
    linarith
  
  exact s_two_not_zero specific_case.symm

example : ¬ prop2 s_three s_two s_one := by
  unfold prop2
  intro h_eq
  -- (s_three - s_two) - s_one = s_three - (s_two - s_one)
  -- (s_one) - s_one = s_three - (s_one)
  -- 0 = s_two
  -- This is a contradiction because s_two is Sedenion.fromReal 2, which is not 0.
  have h_lhs : (s_three - s_two) - s_one = 0 := by ext i; simp [Sedenion.fromReal]; norm_num
  have h_rhs : s_three - (s_two - s_one) = s_two := by ext i; simp [Sedenion.fromReal]; norm_num
  rw [h_lhs, h_rhs] at h_eq -- h_eq is now 0 = s_two
  
  have s_two_is_not_zero : s_two ≠ 0 := by
    intro H
    let i₀ : Fin 16 := 0
    have : s_two i₀ = (0 : Sedenion) i₀ := congr_fun H i₀
    simp [s_two, Sedenion.fromReal] at this -- 2 = 0
    linarith
  exact s_two_is_not_zero h_eq.symm
