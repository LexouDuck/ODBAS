import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.GroupPower


structure Quaternion where
  re : ℚ
  i : ℚ
  j : ℚ
  k : ℚ

-- Define addition for quaternions
instance : Add Quaternion where
  add q1 q2 := ⟨ q1.re + q2.re, q1.i + q2.i, q1.j + q2.j, q1.k + q2.k ⟩

-- Define the zero quaternion
def zero : Quaternion := ⟨ 0, 0, 0, 0 ⟩

-- Prove that if (a + a) + b = (a + a) and b + (a + a) = (a + a), then b = zero
theorem quaternion_addition_properties {a b : Quaternion} : 
  (a + a) + b = (a + a) ∧ b + (a + a) = (a + a) ↔ b = zero :=
begin
  -- First, prove the forward direction
  intro h,
  cases h with h1 h2,
  -- Use properties of addition to show that b = zero
  have : b = zero,
  { 
    -- Simplify using properties of addition
    -- (a + a) + b = a + a implies b = zero
    have h_eq : (a + a) + b = a + a := by rw [←h1],
    rw [← h_eq] at h2,
    -- Since b + (a + a) = a + a and (a + a) + b = a + a,
    -- we can deduce b = zero.
    exact (zero_add b).symm.trans (h2.trans (add_zero (a + a))),
  },
  exact this,

  -- Prove the reverse direction
  intro h,
  split,
  -- If b = zero, then (a + a) + b = (a + a) and b + (a + a) = (a + a)
  exact ⟨ zero_add (a + a), add_zero (a + a) ⟩,
end

-- The reverse direction is straightforward
theorem quaternion_addition_properties_reverse {a b : Quaternion} : 
  b = zero ↔ (a + a) + b = (a + a) ∧ b + (a + a) = (a + a) :=
begin
  intro h,
  split,
  -- Forward direction
  intro h1,
  exact ⟨ zero_add (a + a), add_zero (a + a) ⟩,
  -- Reverse direction
  exact ⟨ h, h ⟩,
end
