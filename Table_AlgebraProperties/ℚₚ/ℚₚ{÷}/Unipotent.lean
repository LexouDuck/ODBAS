 import Mathlib.Data.Rat.Basic
 import Mathlib.Data.Int.Basic


 variable (Qp : Type) [Field Qp]

 
 def divQp (a b : Qp) : Qp := a / b

 infix:70 " /ₚ " => divQp
 example (a b c : Qp) : (a /ₚ b) /ₚ c ≠ a /ₚ (b /ₚ c) := by
   intro h
   -- rewrite to normal division, can use `simp` but I find the below more explicit
   rw [divQp, divQp, divQp, divQp] at h
   rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv] at h
   rw [mul_assoc, mul_assoc] at h
   rw [mul_inv_rev, mul_inv_rev] at h
   simp at h

   -- If division was associative, then (a * (b⁻¹ * c⁻¹)) = a * ((b * c)⁻¹)
   --  which implies b⁻¹ * c⁻¹ = (b * c)⁻¹.
   
   -- We can do this by showing that 1/b / c = 1/(b * c) does not generally hold
   -- This will be the same as showing 1/b * 1/c ≠ 1/(b*c)

   -- (a/b)/c = a/(b/c)
   -- a * b⁻¹ * c⁻¹ ≠ a * (b*c⁻¹)⁻¹
   -- a * b⁻¹ * c⁻¹ ≠ a * b⁻¹ * c
   -- b⁻¹ * c⁻¹ ≠ b⁻¹ * c
   -- c⁻¹ ≠ c. which we can easily create
   let a := 1
   let b := 2
   let c := 3
   
   have : (a / Qp.ofRat b) / Qp.ofRat c ≠ a / (Qp.ofRat b / Qp.ofRat c) := by
    have : (Qp.ofRat b) ≠ 0 := by
      simp
      exact Rat.ofInt_ne_zero.mpr (Int.ne_of_gt (by norm_num))
    have : (Qp.ofRat c) ≠ 0 := by
      simp
      exact Rat.ofInt_ne_zero.mpr (Int.ne_of_gt (by norm_num))
    have : (Qp.ofRat c) ≠ 1 := by
      simp
      exact Rat.ofInt_ne_zero.mpr (Int.ne_of_gt (by norm_num))
    simp [divQp, div_eq_mul_inv]
    --rw [mul_inv_cancel (Qp.ofRat c)] at this
    have h1 : (Qp.ofRat c)⁻¹ ≠ (Qp.ofRat c) := by
        intro h1'
        have h2 : (Qp.ofRat c) * (Qp.ofRat c) = 1 := by
          rw [<- h1']
          exact inv_mul_self (Qp.ofRat c)
        simp at h2
        have h3 : (3 : Rat) * (3 : Rat) = 1 := by
          exact Rat.eq_of_rat_cast h2
        norm_num at h3
    
    have h4 : (Qp.ofRat a * (Qp.ofRat b)⁻¹) * (Qp.ofRat c)⁻¹ ≠ Qp.ofRat a * ((Qp.ofRat b * (Qp.ofRat c)⁻¹)⁻¹) := by
        simp [divQp, div_eq_mul_inv]
        intro h4'
        have h5 : (Qp.ofRat c)⁻¹ = (Qp.ofRat c) := by
          have h6 : (Qp.ofRat b)⁻¹ * (Qp.ofRat c)⁻¹ = (Qp.ofRat b)⁻¹ * (Qp.ofRat c) := by
            simp [divQp, div_eq_mul_inv] at h4'
            exact (inv_mul_eq_inv_mul_iff_left (a * b⁻¹)).mp h4'
          exact mul_inv_cancel_left (Qp.ofRat b) h6

        exact h1 h5

    exact h4

 -- Show that the inverse property holds for division.  Specifically, a / b * b = a
 example (a b : Qp) (hb : b ≠ 0) : (a /ₚ b) * b = a := by
  rw [divQp, div_eq_mul_inv]
  rw [mul_comm]
  rw [mul_inv_cancel hb]

 --change this to unipotent
 -- An element x is unipotent if (x - 1)^n = 0 for some n >= 1
 -- In this context, we want to find an 'a' such that (a /ₚ a - 1)^n = 0

 -- Let's try to show that a / a = 1, so a / a - 1 = 0
 -- so that (0)^n = 0

 example (a : Qp) (ha : a ≠ 0): (a /ₚ a) - 1 = 0 := by
    rw [divQp, div_eq_mul_inv]
    rw [mul_inv_cancel ha]
    ring

 --An example of a unipotent element
 example (a : Qp) (ha : a ≠ 0): ((a /ₚ a) - 1)^2 = 0 := by
  have h1 : (a /ₚ a) - 1 = 0 := by
    rw [divQp, div_eq_mul_inv]
    rw [mul_inv_cancel ha]
    ring
  rw [h1]
  ring

 --Another example of a unipotent element

 def isUnipotent (x : Qp) : Bool :=
  ∃ (n : Nat), (x - 1)^n = 0

 example (a : Qp) (ha : a ≠ 0): isUnipotent (a /ₚ a) := by
  unfold isUnipotent
  use 1
  have h1 : (a /ₚ a) - 1 = 0 := by
    rw [divQp, div_eq_mul_inv]
    rw [mul_inv_cancel ha]
    ring
  rw [h1]
  ring

 --example to show 1 is unipotent
 example : isUnipotent (1 : Qp) := by
  unfold isUnipotent
  use 1
  norm_num

 --example to show 0 is not unipotent
 example : ¬ isUnipotent (0 : Qp) := by
  unfold isUnipotent
  intro h1
  cases h1 with n h2
  simp at h2
  have h3 : (-1 : Qp) ^ n = 0 := by
    exact h2
  cases n
  case zero =>
    simp at h3
  case succ n' =>
    simp at h3
    cases n'
    case zero =>
      norm_num at h3
    case succ n'' =>
      simp at h3
      cases n''
      case zero =>
        norm_num at h3
      case succ n''' =>
        simp at h3
