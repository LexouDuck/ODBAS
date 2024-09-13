import data.set.basic

-- Define the set D as an example
def D : set ℕ := {1, 2, 3}

-- Prove that the subset relation is antisymmetric
theorem subset_antisymmetric {a b : set ℕ} : (a ⊆ b) → (b ⊆ a) → a = b :=
begin
  intros h1 h2,
  ext x,
  split,
  { intro hx,
    exact h1 hx },
  { intro hx,
    exact h2 hx }
end
