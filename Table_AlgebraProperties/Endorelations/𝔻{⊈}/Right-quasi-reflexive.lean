-- Define the set D
universe u
variable {𝔻 : Type u}

-- Define the relation ⊈ on D, where ⊈ means "not a subset of"
def not_subset (a b : set 𝔻) : Prop := ¬(a ⊆ b)

-- Define the right-quasi-reflexivity property
def right_quasi_reflexive (rel : set 𝔻 → set 𝔻 → Prop) : Prop :=
  ∀ {a b : set 𝔻}, rel a b → rel b b

-- Prove that ⊈ is not right-quasi-reflexive
theorem not_right_quasi_reflexive_not_subset : ¬ right_quasi_reflexive not_subset :=
begin
  unfold right_quasi_reflexive,
  intro h,
  -- Pick any set, say b, and show the contradiction
  let b : set 𝔻 := {x | true},
  -- We know b ⊈ b does not hold, because b ⊆ b is always true
  have : b ⊆ b := set.subset.refl b,
  -- Thus, ¬(b ⊆ b) is false
  have not_b_not_b : ¬ not_subset b b := this,
  -- Contradiction
  exact not_b_not_b (h this),
end
