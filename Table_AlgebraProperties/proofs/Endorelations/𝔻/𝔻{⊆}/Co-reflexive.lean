def a : set ℕ := {1} -- a is the set {1}
def b : set ℕ := {1, 2} -- b is the set {1, 2}

-- Prove that a is a subset of b
example : a ⊆ b := 
begin
  intros x hx, -- Assume x ∈ a
  cases hx, -- Since a = {1}, we only need to prove x = 1
  -- x = 1 is in b, so a ⊆ b holds
  simp,
end

-- Prove that a is not equal to b
example : a ≠ b :=
begin
  intro h_eq, -- Assume a = b
  -- Check for a contradiction
  have h := h_eq, -- Use the assumption
  simp at h, -- Simplify the assumption (a = {1}, b = {1, 2})
  -- Show contradiction by observing b contains an element not in a
  have h_ne : 2 ∉ a,
  { simp }, -- The element 2 is not in a = {1}
  rw h at h_ne, -- Apply the equality a = b, which leads to contradiction
end
