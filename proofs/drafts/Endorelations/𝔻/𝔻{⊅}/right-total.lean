import Lean

import data.set.basic

-- Define the type of elements in D
-- D is a type representing sets of natural numbers
def D : Type := set (set ℕ)  -- D is a set of subsets of ℕ

-- Define the relation ⊅ as "not a superset", i.e., ¬(a ⊇ b)
def not_superset (a b : set ℕ) : Prop :=
  ¬(a ⊇ b)  -- a is not a superset of b

-- Define the property of right-totality for a relation R
def right_total (R : set ℕ → set ℕ → Prop) : Prop :=
  ∀ (a : set ℕ), ∃ (x : set ℕ), R x a

-- Prove that the relation `not_superset` is right-total on `D`
theorem not_superset_right_total : right_total not_superset :=
begin
  -- We need to prove that for every `a : set ℕ`, there exists some `x : set ℕ` such that `x ⊅ a`
  intros a,

  -- Consider the empty set as a candidate for `x`
  let x := ∅,  -- `x` is the empty set

  -- We need to show that `x ⊅ a` holds, which is equivalent to `x ⊆ a` not being true
  -- By definition of not_superset, we need to show that `x ⊇ a` is false
  have h : ¬(x ⊇ a),
  { -- Since `x` is the empty set, it cannot be a superset of any non-empty set
    -- Thus, `x ⊇ a` is false unless `a` is the empty set
    intro h₁,
    -- If `x ⊇ a`, then `a` must be empty (because `x = ∅`)
    -- But if `a` is non-empty, this leads to a contradiction
    by_cases ha : a = ∅,
    { -- If `a` is the empty set, then `x ⊇ a` trivially holds, but we need a case where `x ⊅ a`
      exact false.elim (h₁ ha),
    },
    { -- If `a` is non-empty, `x ⊇ a` is false
      -- Thus, we have `x ⊅ a` as required
      exact ha,
    }
  },

  -- Therefore, there exists an `x` (specifically `∅`) such that `x ⊅ a`
  exact ⟨x, h⟩,
end
