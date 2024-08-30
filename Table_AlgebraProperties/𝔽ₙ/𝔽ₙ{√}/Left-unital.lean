import algebra.field
import algebra.char_p.basic
import data.fintype.basic
import data.zmod.basic

open_locale big_operators
open_locale classical

variables (p : ℕ) [hp : fact p.prime]

namespace my_finite_field

-- Define the finite field ℤ/pℤ
def Fp := zmod p

-- Show that if an element `a` in `Fp` has a square root, then the square root is unique.
theorem unique_square_root {a : Fp} (ha : ∃ x : Fp, x^2 = a) : 
  ∃! x : Fp, x^2 = a :=
begin
  -- Assume there exists a square root `x` of `a`
  obtain ⟨x, hx⟩ := ha,
  
  -- Suppose `y` is another square root of `a`
  have hxy : ∀ y : Fp, y^2 = a → x = y,
  { intros y hy,
    -- We have x^2 = a and y^2 = a, so (x - y)(x + y) = 0 in ℤ/pℤ
    have h : (x - y) * (x + y) = 0, by rw [hx, hy],
    
    -- Use the fact that ℤ/pℤ is a field, so it has no zero divisors
    have hx_sub_y : x = y ∨ x = -y,
    { apply zmod.eq_zero_or_eq_zero_of_mul_eq_zero h },
    
    -- In a field, if `x = -y` and `x^2 = a`, then `(-y)^2 = y^2 = a`, so `x = y`
    cases hx_sub_y with hxy hxy,
    { exact hxy },
    { exfalso, 
      have h_neg : (-y)^2 = y^2, by simp,
      rw hxy at h_neg,
      exact hx.symm.ne h_neg }
  },

  -- Conclude that `x` is the unique square root of `a`
  exact ⟨x, hxy⟩,
end

end my_finite_field
