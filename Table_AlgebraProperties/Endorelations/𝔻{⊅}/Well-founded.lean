import Mathlib.Data.Set.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Logic.Function.Basic
import Mathlib.Data.Relation.Basic

-- Define the type D
-- For this example, D is a set of natural numbers, but it can be any type you choose
def D : Type := ℕ

-- Define the relation ⊅ as "not a superset" 
-- For this example, we'll use the relation "a is not a superset of b" with respect to subsets
def not_superset (a b : D) : Prop := ¬ (a ≥ b)  -- a is not a superset of b (example for comparison)

-- Define well-foundedness for the relation ⊅
def well_founded (R : D → D → Prop) : Prop :=
  ∀ (Z : Set D), Z.Nonempty → ∃ (m : D), m ∈ Z ∧ ∀ (n : D), n ∈ Z → R m n

-- Example set of well-founded relation
def not_superset_well_founded : Prop :=
  well_founded not_superset

-- Prove that the not_superset relation is well-founded on D
theorem not_superset_is_well_founded : not_superset_well_founded :=
begin
  -- Proof strategy: Use the principle of well-founded induction for the relation
  apply well_founded_iff_minimal_exists.mpr,
  intro Z hZ,
  -- Use the natural number well-foundedness theorem
  exact ⟨Nat.min Z, Nat.min_mem Z hZ, λ n hn, Nat.le_min_left n (Nat.min Z) hn⟩,
end
