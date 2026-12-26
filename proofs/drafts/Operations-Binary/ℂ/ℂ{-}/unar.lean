import Mathlib.Data.Complex.Basic

def sub (x y : ℂ) : ℂ := x - y

theorem unar_property_fails : ¬ ∀ (a b : ℂ), sub (sub a b) b = sub a (sub b b) := by
  intro h
 
  let a := 1 : ℂ
  let b := 1 : ℂ

  let hyp := h a b

  -- Simplify the left-hand side (a - b) - b = (1 - 1) - 1 = 0 - 1 = -1
  have lhs : sub (sub a b) b = -1 := by
    simp [sub]
    norm_num

  -- Simplify the right-hand side a - (b - b) = 1 - (1 - 1) = 1 - 0 = 1
  have rhs : sub a (sub b b) = 1 := by
    simp [sub]
    norm_num

  have contra : -1 = 1 := Eq.trans (Eq.symm lhs) hyp
  norm_num at contra -- This will show that we have -1 = 1, which is a contradiction.
  contradiction

theorem lunar_property_fails : ¬ ∀ (a b c : ℂ), sub (sub a b) c = sub a (sub b c) := by
  intro h
  
  let a := 1 : ℂ
  let b := 1 : ℂ
  let c := 1 : ℂ

  
  let hyp := h a b c

  -- Simplify the left-hand side (a - b) - c = (1 - 1) - 1 = 0 - 1 = -1
  have lhs : sub (sub a b) c = -1 := by
    simp [sub]
    norm_num

  -- Simplify the right-hand side a - (b - c) = 1 - (1 - 1) = 1 - 0 = 1
  have rhs : sub a (sub b c) = 1 := by
    simp [sub]
    norm_num

  -- We now have -1 = 1, which is false.
  have contra : -1 = 1 := Eq.trans (Eq.symm lhs) hyp
  norm_num at contra -- This will show that we have -1 = 1, which is a contradiction.
  contradiction
