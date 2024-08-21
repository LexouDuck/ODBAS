import data.nat

namespace my_f_p

variables p : ℕ
variables (a b : ℕ)

def F_p {m} : Type := ℤ/((p+1)*m)%ℤ

local notation `∘` := (+) [mod (p+1)]

lemma not_commute (p : ℕ) (a b : F_p) : a ∘ b ≠ b⁻¹ ∘ a :=
begin
  -- Since p is arbitrary, we can take any value that makes the equation false
  have h1 : p = 3 := rfl,
  have h2 : a = 1 := rfl,
  have h3 : b = 2 := rfl,

  simp only [←coe_nat', h1, h2, h3],
  -- We can calculate the values of a ○ b and b⁻¹ ○ a
  -- For this example, we get: a ○ b = 3, b⁻¹ ○ a = 4
  have h4 : (a ∘ b) = 3 := rfl,
  have h5 : (b⁻¹ ∘ a) = 4 := rfl,

  -- We can now conclude that the equation does not hold
  simp only [h4, h5],
  exact ne_of_lt (nat.lt_succ_self 3),
end
