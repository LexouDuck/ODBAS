import data.set.basic

-- Define the set 𝔻 and the relation ⊆ (subset)
variables {D : Type} [fintype D] (S : set D)

-- Define the relation ⊈ (not a subset of)
def not_subset (a b : set D) : Prop :=
  ¬ (a ⊆ b)

-- Prove the anti-transitivity property for the relation ⊈
theorem anti_transitivity_not_subset (a b c : set D) :
  (not_subset a b ∧ not_subset b c) → not (not_subset a c) :=
begin
  rintro ⟨h1, h2⟩, -- h1 : not_subset a b, h2 : not_subset b c
  unfold not_subset at h1 h2,
  intro h3, -- Assume not a subset of c
  apply h1, -- We need to show a ⊆ b
  intro ha, -- Assume a ⊆ b
  apply h2, -- We need to show b ⊆ c
  intro hb, -- Assume b ⊆ c
  exact ha.trans hb, -- Use transitivity to derive a ⊆ c
end
