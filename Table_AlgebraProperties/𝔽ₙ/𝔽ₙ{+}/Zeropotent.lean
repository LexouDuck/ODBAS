import Mathlib.Data.ZMod.Basic

-- Define p as a prime number
def p : ℕ := 5

-- Define F_p as the finite field with p elements
def F_p := ZMod p

-- Prove that (a + a) + b = (a + a) if and only if b = 0
example (a b : F_p) : (a + a) + b = (a + a) ↔ b = 0 :=
begin
  split,
  { intro h,
    -- Use `add_assoc` and `eq_zero_of_add_eq_self_left` to handle the proof
    exact F_p.add_assoc a a b ▸ eq_zero_of_add_eq_self_left h, },
  { intro h,
    -- Simplify using `add_zero`
    exact (by simp [h]), }
end

-- Prove that b + (a + a) = (a + a) if and only if b = 0
example (a b : F_p) : b + (a + a) = (a + a) ↔ b = 0 :=
begin
  split,
  { intro h,
    -- Use `add_assoc` and `eq_zero_of_add_eq_self_right` to handle the proof
    exact F_p.add_assoc b a a ▸ eq_zero_of_add_eq_self_right h, },
  { intro h,
    -- Simplify using `zero_add`
    exact (by simp [h]), }
end
