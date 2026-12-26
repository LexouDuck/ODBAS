import data.set.basic

-- Define the universal set and the power set
variables {α : Type*} (U : set α) -- `U` is our universal set
def D := set.univ : set (set α) -- `D` is the power set of `U`, but we use `set.univ` for demonstration

-- Define the relation ⊇
def superset (a b : set α) : Prop := b ⊇ a

-- Right-totality property
def right_total (R : set (set α) → set (set α) → Prop) :=
  ∀ (a : set α), ∃ (x : set α), R a x

-- Prove that ⊇ is right-total on D
theorem right_total_superset : right_total superset :=
begin
  -- Let `a` be an arbitrary subset of `U`
  intros a,
  -- We need to find some `x` in `D` such that `x ⊇ a`
  -- Since `D` is the power set of `U`, any subset `U` will work
  use U,
  -- Show that `U ⊇ a`
  exact subset_univ a,
end
