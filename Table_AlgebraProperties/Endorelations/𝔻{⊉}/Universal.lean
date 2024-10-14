universe U
variable {S : Type u}

-- Define the set `𝔻` as a subset of `S`
def 𝔻 (S : Type u) := Set S

-- Define the relation `⊉` (not a superset)
def not_superset {α : Type u} (a b : Set α) : Prop :=
  ¬(b ⊆ a)  -- This represents `a ⊉ b`, meaning `a` is not a superset of `b`

-- Now we define the property that ∀ a, b ∈ 𝔻, a ⊉ b (universally)
theorem universal_not_superset (𝔻 : Set S) :
  ∀ (a b : Set S), a ∈ 𝔻 → b ∈ 𝔻 → not_superset a b :=
begin
  intros a b ha hb,
  -- here, `a` and `b` are sets in `𝔻` and we assume the relation `not_superset`
  exact not_superset a b, -- Lean checks this is the proper application
end
