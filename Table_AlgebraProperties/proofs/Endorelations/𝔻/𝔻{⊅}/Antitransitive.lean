iimport data.set.basic


-- Define the set D
def D : set ℕ := {1, 2, 3}

-- Define the relation ⊅ as "not a subset"
def not_subset (a b : set ℕ) : Prop := ¬ (a ⊆ b)

-- Assume a, b, c are subsets of D
variables {a b c : set ℕ}

-- Define the antitransitivity property
theorem antitransitive_not_subset (h₁ : not_subset a b) (h₂ : not_subset b c) : not_subset a c :=
begin
  -- Suppose a ⊆ c
  intro h₃,
  
  -- Derive a contradiction from the fact that a ⊆ c
  -- This means that a should be a subset of b or b should be a subset of c, 
  -- which contradicts our assumptions h₁ and h₂.
  have h₄ : a ⊆ b := λ x hx, begin
    -- From a ⊆ c and h₂, we should derive a ⊆ b
    apply h₂,
    intro x hx,
    apply h₃,
    exact λ hx', hx' hx,
  end,

  -- Apply the hypothesis h₁ to get a contradiction
  exact h₁ h₄,
end
