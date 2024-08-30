import Mathlib.Algebra.Group.Defs

-- Define the type of our set S
variable {S : Type} [Group S]

-- Define the binary operation (in Lean 4, this is provided by the group structure)
variable (a b : S)

-- Define the identity property
def isIdentity (e : S) : Prop :=
  ∀ x : S, (x * e = x) ∧ (e * x = x)

-- Prove that if e1 and e2 are identity elements, then e1 = e2
theorem uniqueIdentity (e1 e2 : S) :
  isIdentity e1 → isIdentity e2 → e1 = e2 :=
begin
  intro h1, intro h2,
  -- Use the fact that e1 and e2 are identity elements
  have : e1 = e2,
  { calc
      e1 = e1 * e2 : by rw [h1 e1].1
      ... = e2 : by rw [h2 e2].2
      ... = e2 * e1 : by rw [h2 e2].2
      ... = e1 : by rw [h1 e1].1 },
  exact this,
end

-- Example to show the unique identity in a group
example : ∃! e : S, isIdentity e :=
  ⟨1, by { intros e h, exact uniqueIdentity 1 e (group.one_mul 1) (group.mul_one e) },
    λ e h, uniqueIdentity 1 e (group.one_mul 1) (group.mul_one e)⟩

end
