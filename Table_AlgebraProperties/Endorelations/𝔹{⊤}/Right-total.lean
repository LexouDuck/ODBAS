import Mathlib.Data.Bool

-- Define the Boolean set 𝔹
def B : Type := Bool

-- Define a relation (example: the logical OR)
def rel : B → B → Prop
| true, _ => true   -- true can relate to anything
| false, false => true  -- false relates to false
| false, true => false -- false cannot relate to true

-- Prove that the relation is right-total
theorem right_total (a : B) : ∃ x : B, rel x a :=
begin
  match a with
  | true => 
      -- If a is true, we can choose x = true
      use true,
      apply rel,
  | false =>
      -- If a is false, we can choose x = false
      use false,
      apply rel,
  end
end

-- Test the theorem for both elements in 𝔹
#eval right_total true  -- Should yield (true)
#eval right_total false -- Should yield (false)
