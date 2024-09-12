import data.set.basic

-- Define an example set D
def D : set (set ℕ) := {{1}, {2}, {3}}

-- Define the relation `not_superset` (⊅) on elements of set `D`
def not_superset (a b : set ℕ) : Prop :=
  ¬ (b ⊆ a)

-- Show that `not_superset` is not left-unique
-- (a ⊅ b) ∧ (a ⊅ c) ⇒ (b ≠ c)
example : ∃ a b c : set ℕ, (not_superset a b) ∧ (not_superset a c) ∧ (b ≠ c) :=
begin
  use ({1}, {2}, {3}),
  split,
  { -- {2} ⊅ {1}, meaning {2} is not a subset of {1}
    unfold not_superset, 
    intro h,
    have : 2 ∈ {1} := h 2 (by simp),
    simp at this,
  },
  split,
  { -- {3} ⊅ {1}, meaning {3} is not a subset of {1}
    unfold not_superset,
    intro h,
    have : 3 ∈ {1} := h 3 (by simp),
    simp at this,
  },
  { -- {2} ≠ {3}
    exact set.ne_of_mem_of_not_mem (by simp) (by simp),
  },
end

-- Show that `not_superset` is not right-unique
-- (b ⊅ a) ∧ (c ⊅ a) ⇒ (b ≠ c)
example : ∃ a b c : set ℕ, (not_superset b a) ∧ (not_superset c a) ∧ (b ≠ c) :=
begin
  use ({1}, {2}, {3}),
  split,
  { -- {1} ⊅ {2}, meaning {1} is not a superset of {2}
    unfold not_superset,
    intro h,
    have : 1 ∈ {2} := h 1 (by simp),
    simp at this,
  },
  split,
  { -- {3} ⊅ {2}, meaning {3} is not a superset of {2}
    unfold not_superset,
    intro h,
    have : 3 ∈ {2} := h 3 (by simp),
    simp at this,
  },
  { -- {1} ≠ {3}
    exact set.ne_of_mem_of_not_mem (by simp) (by simp),
  },
end
