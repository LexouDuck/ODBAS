import Mathlib.Data.ZMod.Basic

/-!
### Additive Idempotents in ZMod p
-/

-- 0 is additively idempotent
theorem zmod_add_idempotent_zero (p : ℕ) : (0 : ZMod p) + 0 = 0 := 
  add_zero _

-- Only 0 is additively idempotent
theorem zmod_add_idempotent_only_zero (p : ℕ) (a : ZMod p) (h : a + a = a) : a = 0 := by
  rw [← add_zero a, ← neg_add_self a, add_assoc, h, neg_add_self, zero_add]

/-!
### Multiplicative Idempotents in ZMod p
-/

-- 0 is multiplicatively idempotent  
theorem zmod_mul_idempotent_zero (p : ℕ) : (0 : ZMod p) * 0 = 0 := 
  zero_mul _

-- 1 is multiplicatively idempotent
theorem zmod_mul_idempotent_one (p : ℕ) : (1 : ZMod p) * 1 = 1 := 
  mul_one _

/-!
### Complete Characterization (for prime p)
-/

theorem zmod_mul_idempotent_iff (p : ℕ) [Fact (Nat.Prime p)] (a : ZMod p) : 
    a * a = a ↔ a = 0 ∨ a = 1 := by
  constructor
  · intro h
    rw [← mul_sub_left_distrib, sub_eq_zero, mul_eq_zero] at h
    exact h.imp_right (fun h₁ => sub_eq_zero.mp h₁)
  · rintro (rfl | rfl) <;> simp
