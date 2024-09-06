import Mathlib.Data.Set.Basic

-- Define the universe of sets
variables {α : Type*} -- α is a type, and we are working with sets of α

-- Suppose A and B are subsets of α
variables (A B : Set α)

-- Define a counterexample to the symmetry of subset relation
example : A ⊆ B → ¬ (B ⊆ A) := by
  intro h,
  -- Choose a counterexample
  let A : Set ℕ := {1} -- For example, set A with one element
  let B : Set ℕ := {1, 2} -- And set B with two elements

  -- Assume A ⊆ B
  have hA_sub_B : A ⊆ B := by
    intro x
    intro hx
    exact Set.mem_insert_of_mem hx

  -- Show that B ⊆ A does not hold
  by_contradiction hB_sub_A
  -- Extract a counterexample
  have counterexample : 2 ∈ B ∧ 2 ∉ A := ⟨Set.mem_insert_of_mem (Set.mem_singleton 2), not_mem_singleton _⟩
  -- Apply the counterexample
  exact counterexample.2 (hB_sub_A (Set.mem_insert 2 (Set.mem_insert_of_mem (Set.mem_singleton 1))))

end
