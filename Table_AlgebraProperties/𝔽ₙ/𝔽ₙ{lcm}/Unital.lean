-- Define the type S and the binary operation.
variables {S : Type} (circ : S → S → S)

-- Define what it means for an element to be an identity.
def is_identity (e : S) : Prop :=
  ∀ (a : S), circ a e = a ∧ circ e a = a

-- Prove the uniqueness of the identity element.
theorem unique_identity (e₁ e₂ : S) :
  is_identity circ e₁ → is_identity circ e₂ → e₁ = e₂ :=
begin
  -- Assume e₁ and e₂ are both identity elements.
  intros h₁ h₂,

  -- Apply the property of identity on e₁ and e₂.
  have h₁e₂ : circ e₂ e₁ = e₁,
  { specialize h₁ e₂,
    exact h₁.1 },

  have h₂e₁ : circ e₁ e₂ = e₂,
  { specialize h₂ e₁,
    exact h₂.1 },

  -- Use the property of e₂ being an identity on e₁.
  have h₂e₁_eq_e₁ : circ e₁ e₂ = e₁,
  { specialize h₂ e₁,
    exact h₂.1 },

  have h₁e₂_eq_e₂ : circ e₂ e₁ = e₂,
  { specialize h₁ e₂,
    exact h₁.1 },

  -- Since e₁ = circ e₁ e₂ and e₂ = circ e₂ e₁, we can conclude that e₁ = e₂.
  exact eq.trans h₁e₂_eq_e₂ h₂e₁,
end
