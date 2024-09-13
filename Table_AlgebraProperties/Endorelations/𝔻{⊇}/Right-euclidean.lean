import data.set.basic

-- Define the set 𝔻 and the superset relation ⊇
variable {D : Type} [set D]  -- General type D

-- Define the superset relation
def superset (a b : set D) : Prop := a ⊇ b

-- Define the right-euclidean property
def right_euclidean (R : set D → set D → Prop) : Prop :=
  ∀ (a b c : set D), R a b → R a c → R b c

-- Proof that ⊇ is not right-euclidean
example : ¬ right_euclidean superset :=
begin
  -- Provide a counterexample to show that ⊇ is not right-euclidean
  intros H,
  -- Assume ⊇ is right-euclidean
  let a := {1, 2} : set ℕ,
  let b := {2} : set ℕ,
  let c := {3} : set ℕ,

  -- Check the assumptions
  have hab : superset a b, by simp [superset], -- a ⊇ b
  have hac : superset a c, by simp [superset], -- a ⊇ c

  -- Use the right-euclidean property assumption
  have hbc : superset b c, from H a b c hab hac,

  -- This is the point where we need to show that `b ⊇ c` does not hold
  -- Check if b ⊇ c is true
  have not_b_c : ¬ (superset b c), by simp [superset], -- b ⊇ c is false

  -- Conclude that our assumption leads to a contradiction
  exact not_b_c (hbc),
end
