import algebra.field
import data.finset

-- Define a finite field with characteristic n
variables {α : Type*} [field α] [fintype α] [char_p α ℕ]

-- Assume the field has characteristic n
variable (n : ℕ)

-- The field's characteristic is n
variables [char_p α n]

-- Define a property for addition in this field
def addition_property (a : α) : Prop :=
  a + a = a

-- The theorem we want to prove
theorem addition_property_of_char_2 (a : α) : addition_property a ↔ (char_p α 2) :=
begin
  -- If the characteristic of the field is 2, then a + a = a for all elements
  split,
  { intro h,
    exact char_p.char_eq_two α },
  { intro h,
    have h1 : ∀ x : α, x + x = x,
    { intro x,
      exact h },
    exact h1 }
end
