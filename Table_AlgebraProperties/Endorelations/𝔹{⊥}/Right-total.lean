import Mathlib.Data.Set.Basic
import Mathlib.Data.Bool

open Set

-- Define the set 𝔹
def B : Set Bool := { false, true }

-- Define the relation ⊥
def relation : Set (Bool × Bool) := { (false, false) }

-- Define right-totality
def right_total (S : Set Bool) (R : Set (Bool × Bool)) : Prop :=
  ∀ a ∈ S, ∃ x ∈ S, (x, a) ∈ R

-- Prove that the relation is not right-total
theorem relation_not_right_total : ¬ right_total B relation :=
begin
  -- Assume it is right-total
  intro h,
  -- Consider the element ⊤
  have h_top : ⊤ ∈ B := by simp,
  specialize h ⊤ h_top,
  -- Extract the existential quantifier
  rcases h with ⟨x, hx, hr⟩,
  -- Now we check if the relation holds
  cases hx; simp at hr,
  -- If x is ⊥
  -- (⊥, ⊤) ∉ relation, contradiction
  have contradiction : (false, true) ∉ relation := by simp,
  contradiction
end
