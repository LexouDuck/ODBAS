universe u
constant 𝔻 : Type u

-- Define the subset relation on 𝔻
def subset (a b : 𝔻) : Prop := ∀ x : 𝔻, (x = a → x = b)

-- Define the "not subset" relation, i.e., a is not a subset of b
def not_subset (a b : 𝔻) : Prop := ¬(subset a b)

-- State that the universal property (a ⊈ b for all a, b in 𝔻) is false
theorem not_universal_not_subset (a : 𝔻) : ¬ ∀ b : 𝔻, not_subset a b :=
begin
  -- Proof by contradiction: assume that for all b, a is not a subset of b
  intro h,
  -- Choose a specific element a for both a and b
  specialize h a,
  -- By definition, subset a a holds, because a is always a subset of itself
  have subset_self : subset a a,
  {
    -- To show that a ⊆ a, we must show that for all x, if x = a, then x = a
    intro x,
    intro hxa,
    exact hxa,
  },
  -- Now, we have a contradiction because h states that a ⊈ a, which is false
  contradiction,
end
