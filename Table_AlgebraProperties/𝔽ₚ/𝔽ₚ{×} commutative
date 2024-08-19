import algebra.field
import algebra.char_p.basic

open_locale classical -- to use classical logic

-- Commutativity of multiplication in a finite field
theorem mul_comm (p : ℕ) [hp : fact p.prime] (a b : ℕ) :
  a * b = b * a :=
begin
  
  have h : ∀ a b : ℕ, a * b = b * a,
  { intros a b,
    -- Use the fact that multiplication is commutative in fields
    exact mul_comm a b, },

  -- Apply the theorem
  exact h a b,
end
