import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Algebra.Group.Defs

-- Let's work in a finite field `𝔽_q` where `q` is not prime
variables {F : Type*} [Field F] [Fintype F]

open Classical

-- Multiplicative group of F, `F^×`
def mul_group (F : Type*) [Field F] := Units F

-- The statement we want to prove does not hold
example (a b c : F) : a * (b * c) ≠ (a * b) * (a * c) :=
begin
  -- To prove inequality, provide a counterexample or general proof
  intro h,
  -- Expanding both sides
  have eq_lhs : a * (b * c) = a * b * c := by rw [mul_assoc],
  have eq_rhs : (a * b) * (a * c) = a * a * (b * c) := by rw [mul_mul_mul_comm],
  
  -- Rewriting both sides using the assumptions
  rw [eq_lhs, eq_rhs] at h,
  
  -- Now we have `a * b * c = a * a * (b * c)`
  -- which implies `a * b * c = a^2 * b * c`
  -- Dividing both sides by `b * c` (which is valid since `b * c ≠ 0` in `F^×`)
  have neq : a = a * a,
  { 
    exact mul_left_cancel₀ (mul_ne_zero (show b ≠ 0, from (units.ne_zero b)) (show c ≠ 0, from (units.ne_zero c))) h,
  },
  
  -- Simplifying this would show a contradiction
  -- Except if `a = 1`, this should not hold
  have ha1 : a = 1,
  { 
    rw ← one_mul a,
    exact (mul_left_cancel₀ (show a ≠ 0, from (units.ne_zero a))).mpr neq,
  },
  
  -- We can try a specific example to show contradiction
  by_contra habc,
  apply habc,
  -- Provide specific values for a, b, c that are not 1
  set a := (2 : F) with ha,
  set b := (3 : F) with hb,
  set c := (4 : F) with hc,
  
  -- Calculating both sides
  have h_lhs : a * (b * c) = (2 : F) * ((3 : F) * (4 : F)),
  have h_rhs : (a * b) * (a * c) = ((2 : F) * (3 : F)) * ((2 : F) * (4 : F)),
  
  rw [h_lhs, h_rhs],
  simp at h,
  have contra : ((2 : F) * ((3 : F) * (4 : F))) ≠ (((2 : F) * (3 : F)) * ((2 : F) * (4 : F))) := by norm_num,
  exact contra,
end
