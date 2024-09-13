import data.set.basic

-- Define the set 𝔻
variables {D : Type} [setoid D]

-- We will show that subset relation is not symmetric.
theorem subset_relation_not_symmetric {D : Type} (a b : set D) :
  (a ⊆ b) → ¬(b ⊆ a) :=
begin
  -- Assume a ⊆ b
  intro h,
  
  -- We need to find an example where b ⊆ a is not true
  -- This is done by showing a counterexample
  -- Assume a = {1} and b = {1, 2}
  have h1 : ∃ (a b : set D), (a ⊆ b) ∧ ¬(b ⊆ a),
  { use ({1} : set D), use ({1, 2} : set D),
    split,
    -- Show a ⊆ b
    { exact subset_of_subset_of_eq (set.subset_insert _ _) (set.subset_insert _ _) },
    -- Show ¬(b ⊆ a)
    { intro h2,
      -- This introduces the assumption that b ⊆ a
      -- We need to show that this leads to a contradiction
      -- Specifically, we need to show that there exists an element in b that is not in a
      have h3 : ∃ x ∈ b, x ∉ a,
      { use 2, -- This is the counterexample where 2 ∈ b but 2 ∉ a
        exact set.mem_insert _ _ },
      exact h3 (h2 _ (set.mem_insert _ _)) },
  -- Conclude that the subset relation is not symmetric
  exact h1,
end
