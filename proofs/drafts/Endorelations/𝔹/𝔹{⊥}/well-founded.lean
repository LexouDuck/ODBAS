import Mathlib.Data.Set.Basic
import Mathlib.Order.WellFounded

inductive BoolType
| bot : BoolType  -- Corresponds to ⊥
| top : BoolType  -- Corresponds to ⊤

def relation : BoolType → BoolType → Prop
| BoolType.bot, BoolType.bot => true    -- ⊥ ○ ⊥
| _, _ => false                          -- No other relations

-- Show that the relation is well-founded
theorem well_founded_relation : WellFounded relation :=
begin
  -- Prove that every non-empty subset has a minimal element
  apply WellFounded.intro (λ Z hZ, _), -- hZ : Z.nonempty
  cases hZ with m hm,                  -- Get an element m from the non-empty set Z
  use m,
  intros n hn,
  -- Show that m is minimal
  cases m,
  { -- Case m = bot (⊥)
    -- Show that bot is minimal in Z
    cases hn with nH nH,
    by_cases h : n = BoolType.bot,
    { -- n = bot, so m = n
      exact true.intro },
    { -- n ≠ bot, so n must be top
      exfalso,
      exact h rfl },
  },
  { -- Case m = top (⊤)
    -- top cannot relate to any other element since only (bot, bot) exists
    cases hn with nH nH,
    by_cases h : n = BoolType.bot,
    { -- n = bot, so it is possible that m is the only element in the relation
      exfalso,
      exact (false.elim (nH h)).to_nonempty },
    { -- n must be top which relates only to itself
      exact false.elim (nH (by simp)) },
  },
end
