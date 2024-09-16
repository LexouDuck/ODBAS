import data.set.basic

-- Define a set 𝔻 as an example
def D : Set (Set ℕ) := { {1}, {2}, {1, 2} }

-- Define the relation ⊈
def not_subset (a b : Set ℕ) : Prop := ¬ (b ⊆ a)
infix:50 " ⊈ " := not_subset

-- Prove the left-euclidean property for ⊈
theorem left_euclidean_not_subset {a b c : Set ℕ} (h1 : b ⊈ a) (h2 : c ⊈ a) : b ⊈ c :=
begin
  -- By definition of ⊈, we have that ¬ (b ⊆ a) and ¬ (c ⊆ a)
  -- Suppose for contradiction that b ⊆ c
  by_contradiction h,
  have h3 : b ⊆ c, from h,
  
  -- Then if b ⊆ c and c ⊆ a, it follows that b ⊆ a
  have h4 : c ⊆ a,
  { 
    -- Since c ⊈ a, it implies ¬ (c ⊆ a)
    exact h2,
  },
  
  -- This contradicts our assumption that b ⊆ a
  exact h1 (subset_trans h3 h4),
end
