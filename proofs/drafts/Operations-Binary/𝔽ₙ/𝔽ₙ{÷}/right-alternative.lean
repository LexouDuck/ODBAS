import Mathlib.Algebra.Field

-- Assume we are working in a field `F`
variables {F : Type*} [Field F] (a b : F)

-- Define the division operation using multiplication by the inverse
def div (x y : F) : F := x * y⁻¹

-- Prove that (b / a) / a = b / (a / a)
example : div (div b a) a = div b (div a a) :=
begin
  -- Compute (b / a) / a
  have h1 : div (div b a) a = (b * a⁻¹) * (a⁻¹)⁻¹,
  { unfold div, rw [div, div], simp [inv_inv] },
  
  -- Simplify the right-hand side
  have h2 : div b (div a a) = b * (a * a⁻¹)⁻¹,
  { unfold div, rw [div, div], simp [inv_inv] },
  
  -- a / a is 1
  have h3 : div a a = 1,
  { unfold div, simp [inv_eq_one_div] },
  
  -- Use the fact that (a * a⁻¹) = 1
  have h4 : (a * a⁻¹)⁻¹ = 1,
  { simp [inv_inv] },

  -- Final simplification
  simp [h1, h2, h3, h4],
end
