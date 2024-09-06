-- Define a set S
variable (S : Set α)  -- Here, α is the type of elements in S

-- Define a binary relation ○ on S
def rel : Set (α × α) := -- This is a relation defined as a subset of S × S

  { (a, b) : α × α | some_condition a b } -- Replace `some_condition` with your specific condition

-- Check if a relation is empty
def isEmpty (a b : α) : Prop :=
  ¬ (a, b) ∈ rel

-- Example usage: Check if the pair (a, b) is not in the relation
example (a b : α) : Prop :=
  isEmpty a b

end
