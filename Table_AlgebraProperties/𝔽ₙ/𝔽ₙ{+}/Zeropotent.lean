import data.zmod.basic

-- Define p as a prime number
def p : ℕ := 5

-- Define F_p as the finite field with p elements
def F_p := zmod p

-- Prove that (a + a) + b = (a + a) if and only if b = 0
example (a b : F_p) : (a + a) + b = (a + a) ↔ b = 0 :=
begin
  split,
  { intro h,
    rw add_assoc at h,
    exact eq_zero_of_add_eq_self_left h, },
  { intro h,
    rw h,
    rw add_zero, }
end

-- Prove that b + (a + a) = (a + a) if and only if b = 0
example (a b : F_p) : b + (a + a) = (a + a) ↔ b = 0 :=
begin
  split,
  { intro h,
    rw ← add_assoc at h,
    exact eq_zero_of_add_eq_self_right h, },
  { intro h,
    rw h,
    rw zero_add, }
end
