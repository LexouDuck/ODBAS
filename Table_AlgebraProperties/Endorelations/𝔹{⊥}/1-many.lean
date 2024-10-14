import Mathlib.Logic.Basic

-- Define the Boolean set B with two elements: ⊥ and ⊤
inductive B : Type
| bot : B -- ⊥
| top : B -- ⊤

open B

-- Define the relation {⊥}, which holds only for (⊥, ⊥)
def relation (a b : B) : Prop :=
  a = bot ∧ b = bot

-- Prove that the relation is left-unique
theorem left_unique : ∀ (a b c : B), relation a b → relation c b → a = c :=
begin
  intros a b c hab hcb,
  cases hab with ha hb,
  cases hcb with hc hb',
  -- Since `b = bot`, both `a` and `c` must be `bot`
  rw ha,
  rw hc,
end

-- Prove that the relation is not right-unique (one-to-many does not apply)
theorem not_right_unique : ¬ (∃ a b c : B, relation a b ∧ relation a c ∧ b ≠ c) :=
begin
  intro h,
  rcases h with ⟨a, b, c, hab, hac, hbc⟩,
  cases hab with ha hb,
  cases hac with ha' hc,
  -- Now `b = bot` and `c = bot`, which contradicts `b ≠ c`
  exfalso,
  apply hbc,
  rw [hb, hc],
end
