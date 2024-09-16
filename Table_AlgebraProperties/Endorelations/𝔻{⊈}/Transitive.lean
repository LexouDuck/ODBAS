import data.set.basic

variables {α : Type*} (S : set α)  -- Define a set S with elements of type α

theorem subset_trans (a b c : α) (h1 : a ⊆ b) (h2 : b ⊆ c) : a ⊆ c :=
begin
  intros x h3,  -- Assume an element x is in a
  have h4 : x ∈ b, from h1 h3,  -- Since x ∈ a and a ⊆ b, then x ∈ b
  exact h2 h4,  -- Since x ∈ b and b ⊆ c, then x ∈ c
end
