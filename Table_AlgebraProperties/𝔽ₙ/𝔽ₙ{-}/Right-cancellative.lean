import data.fin

-- Define the theorem stating that subtraction preserves equality
theorem subtraction_eq_of_eq {n : ℕ} (a b c : ℕ) [fact (n > 0)] :
  a - b = a - c → b = c :=
begin
  -- Assume that `a - b = a - c`
  intro h,
  -- Add `b` to both sides of the equation
  have h1 : a - b + b = a - c + b,
  { rw [←h, add_left_eq_add_right] },
  -- Simplify using the fact that `a - b + b` simplifies to `a`
  have h2 : a = a - c + b,
  { rw [add_sub_cancel'] at h1 },
  -- Subtract `a` from both sides
  have h3 : a - a = (a - c + b) - a,
  { rw [sub_self, h2] },
  -- Simplify to get `0 = -c + b`
  have h4 : 0 = b - c,
  { rw [sub_eq_iff_eq_add] at h3 },
  -- Finally, use the property of zero to conclude `b = c`
  exact h4,
end
