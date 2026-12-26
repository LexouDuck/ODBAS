def D : Type := List ℕ -- For example, let's use lists of natural numbers as elements of D


def superset (a b : D) : Prop :=
  a ⊇ b -- a is a superset of b (using list subset)

-- Coreflexive property definition
def coreflexive (R : D → D → Prop) : Prop :=
  ∀ (a b : D), R a b → a = b

-- Check if superset relation is coreflexive
theorem not_coreflexive_superset : ¬ coreflexive superset :=
begin
  -- Provide a counterexample
  let a : D := [1, 2], -- Example element
  let b : D := [1],    -- Another example element
  have h : superset a b, -- Show that a ⊉ b
  { exact List.subset_of_eq (by rfl), },
  -- Now we need to show that a ≠ b
  have h2 : a ≠ b,
  { intro h_eq,
    -- If they were equal, we would have
    cases h_eq,
  },
  -- Therefore, superset is not coreflexive
  exact h2 h,
end
