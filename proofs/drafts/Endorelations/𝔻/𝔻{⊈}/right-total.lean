import data.set.basic

-- Define the set `𝔻` as a type
def D : Type := ℕ  -- For simplicity, let's take `𝔻` as the set of natural numbers

-- Define the relation `⊈` for natural numbers
def not_subset (a b : D) : Prop := ¬ (a ≤ b)

-- Define the property of right-totality for a relation
def right_total (R : D → D → Prop) : Prop :=
  ∀ (a : D), ∃ (x : D), R x a

-- Prove that the relation `not_subset` is right-total
theorem right_total_not_subset : right_total not_subset :=
begin
  -- Let `a` be an arbitrary element of `D`
  intro a,
  -- We need to find an element `x` in `D` such that `not_subset x a`
  -- For natural numbers, we can choose `x = a + 1` as it will always satisfy `x ⊈ a`
  use (a + 1),
  -- Show that `(a + 1) ⊈ a`
  simp only [not_subset],
  -- We need to prove that ¬ ((a + 1) ≤ a)
  exact not_le_of_gt (nat.lt_add_one a),
end
