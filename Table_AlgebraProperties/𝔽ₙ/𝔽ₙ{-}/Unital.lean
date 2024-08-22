-- Define the type for our set
variables {S : Type} (circ : S → S → S)

-- Define what it means for an element `e` to be an identity element
def is_identity (e : S) : Prop :=
  ∀ a : S, circ a e = a ∧ circ e a = a

-- Theorem stating that identity elements are unique
theorem unique_identity (e1 e2 : S) :
  is_identity circ e1 → is_identity circ e2 → e1 = e2 :=
begin
  -- Assume e1 and e2 are both identity elements
  intros h1 h2,
  -- Show that e1 = e2
  -- Use the fact that e1 is an identity element
  specialize h1 e2,
  -- By definition of identity, we have:
  -- circ e2 e1 = e2 (because e1 is an identity)
  -- But since e1 is also an identity, we have:
  -- circ e2 e1 = e1
  -- Hence, e1 = e2
  exact (and.elim_right h1).symm.trans (and.elim_right (h2 e1)),
end
