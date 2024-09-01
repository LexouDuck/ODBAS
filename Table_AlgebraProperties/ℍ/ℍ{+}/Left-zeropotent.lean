import Mathlib.Algebra.Group.Defs


structure Quaternion where
  re : ℚ
  i : ℚ
  j : ℚ
  k : ℚ

-- Define addition for quaternions
instance : Add Quaternion where
  add q1 q2 := ⟨ q1.re + q2.re, q1.i + q2.i, q1.j + q2.j, q1.k + q2.k ⟩

namespace Quaternion

-- Define the condition we want to prove
theorem b_add_2a_eq_2a (a b : Quaternion) : b + (a + a) = a + a ↔ b = 0 :=
begin
  split,
  -- Forward direction: Assuming b + (a + a) = a + a, show that b = 0
  intro h,
  have h' : b = b + (a + a) - (a + a) := by rw [← h, add_sub_cancel_left],
  simp only [add_sub_cancel_left] at h',
  exact h',

  -- Backward direction: If b = 0, show that b + (a + a) = a + a
  intro h,
  rw h,
  simp,
end

end Quaternion
