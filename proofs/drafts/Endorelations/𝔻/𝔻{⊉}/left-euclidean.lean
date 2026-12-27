import Mathlib.Set

def 𝔻 : Type := Set (Set ℕ)

def not_superset (a b : Set ℕ) : Prop := ¬(b ⊇ a)

def left_euclidean (r : Set ℕ → Set ℕ → Prop) : Prop :=
  ∀ (a b c : Set ℕ), r b a → r c a → r b c

def left_euclidean_not_superset : Prop :=
  left_euclidean not_superset

theorem not_left_euclidean_not_superset : ¬left_euclidean_not_superset := by
  let a : Set ℕ := {1}
  let b : Set ℕ := {2}
  let c : Set ℕ := {2, 3}
  
  -- First, show b is not a superset of a
  have h1 : not_superset b a := by 
    intro h
    -- Since 1 ∉ {2}, `b ⊇ a` is impossible.
    exact (Set.not_mem_empty _ (Set.mem_singleton 1)).elim (h 1 (Set.mem_singleton 1))

  -- Then, show c is also not a superset of a
  have h2 : not_superset c a := by 
    intro h
    -- Since 1 ∉ {2, 3}, `c ⊇ a` is impossible.
    exact (Set.not_mem_empty _ (Set.mem_singleton 1)).elim (h 1 (Set.mem_singleton 1))

  -- However, b is actually a subset of c, so b ⊇ c holds, and thus not_superset b c is false
  have h3 : ¬not_superset b c := by 
    intro h
    -- {2} is a subset of {2, 3}, so `b ⊇ c` holds.
    have : b ⊆ c := by 
      intros x hx
      exact Set.mem_insert_of_mem (Set.mem_singleton_eq.mp hx)
    -- This implies that `not_superset b c` is false.
    exact (Set.not_mem_empty _ (Set.mem_singleton 2)).elim (h 2 this)

  -- Now, since we found a case where `not_superset b a` and `not_superset c a` hold,
  -- but `not_superset b c` does not, the left-Euclidean property fails.
  intro h
  exact h _ _ _ h1 h2 h3
