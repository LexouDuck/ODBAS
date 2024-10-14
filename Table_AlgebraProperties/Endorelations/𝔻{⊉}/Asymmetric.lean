import data.set.basic

def D : Type := { s : set ℕ // s ≠ ∅ } -- Non-empty subsets of natural numbers

def proper_superset (a b : D) : Prop :=
  a.1 ⊃ b.1 -- a is a proper superset of b

example : ∀ (a b : D), proper_superset a b → ¬ proper_superset b a :=
begin
  intros a b h,
  -- We have h : a ⊃ b
  -- By the definition of proper superset, this means:
  -- 1. b is a subset of a, and
  -- 2. a is not equal to b (there is at least one element in a that is not in b)
  
  -- Let's rewrite the definition of proper superset:
  simp [proper_superset] at h,

  -- Assume for the sake of contradiction that b is a proper superset of a
  intro h_b,
  simp [proper_superset] at h_b,

  -- From h_b, we know:
  -- 1. a ⊆ b
  -- 2. b ≠ a (there is at least one element in b that is not in a)

  -- But since h says a ⊃ b, we have that:
  -- 1. b ⊆ a (from h_b),
  -- 2. a ⊄ b (because a is not equal to b)

  -- Therefore, we conclude that both b ⊆ a and a ⊆ b cannot hold simultaneously unless a = b,
  -- which contradicts our assumption. Hence, b cannot be a proper superset of a.

  -- Thus, we conclude ¬ proper_superset b a
  exact false.elim (not_iff_not.mpr h_b h),
end
