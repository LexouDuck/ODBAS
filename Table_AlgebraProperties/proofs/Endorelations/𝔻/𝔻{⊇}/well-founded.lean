import data.set.basic
import tactic

-- Define the set and relation
variables (D : Type) [partial_order D]

-- Define the relation ⊇
def superset (a b : D) : Prop := a ⊇ b

-- Define well-foundedness
def well_founded (R : D → D → Prop) : Prop :=
  ∀ (Z : set D), (∃ x ∈ Z, ∀ y ∈ Z, R y x) → ∃ m ∈ Z, ∀ n ∈ Z, R n m

-- Prove well-foundedness for ⊇
theorem superset_well_founded : well_founded (λ a b, a ⊇ b) :=
begin
  intros Z hZ,
  obtain ⟨x, hx, h⟩ := hZ,
  let m := Inf (set.range (λ z, x)),
  use m,
  split,
  { exact Inf_mem _ (set.range (λ z, x)) },
  intros n hn,
  have h_inf : m ⊇ n,
  { apply Inf_le,
    exact ⟨n, hn⟩ },
  exact h_inf,
end
