import Mathlib.Algebra.Field.Basic
-- Define a theorem about fields
theorem add_left_cancel {α : Type*} [Field α] (a b c : α) : a + b = a + c → b = c :=
begin
  -- Assume the equality a + b = a + c
  intro h,
  -- Use the property of fields that allows us to subtract a from both sides
  exact add_left_cancel h,

end
