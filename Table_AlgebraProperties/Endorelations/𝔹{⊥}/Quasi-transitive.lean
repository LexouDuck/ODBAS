import data.set.basic
import tactic

def B : set bool := {ff, tt}

-- Define the relation ⊥ on 𝔹 as {⊥}, which corresponds to (ff, ff)
def rel : bool → bool → Prop
| ff ff := true
| _ _ := false

-- Quasi-transitive property: 
-- (a ○ b) ∧ (b ○ c) ∧ ¬(b ○ a) ∧ ¬(c ○ b) ⇒ (a ○ c) ∧ ¬(c ○ a)
lemma quasi_transitive {a b c : bool} (h1 : rel a b) (h2 : rel b c) (h3 : ¬ rel b a) (h4 : ¬ rel c b) :
  rel a c ∧ ¬ rel c a :=
begin
  -- We proceed by cases on a, b, and c
  cases a; cases b; cases c,
  -- case 1: a = ff, b = ff, c = ff
  -- We know rel ff ff is true, so the premise holds
  { split,
    { exact h2, -- rel a c is true
    },
    { exact h3, -- ¬ rel c a is true
    }
  },
  -- case 2: a = ff, b = ff, c = tt
  { exfalso, exact h2, -- rel ff tt is false, contradiction
  },
  -- case 3: a = ff, b = tt, c = ff
  { exfalso, exact h1, -- rel ff tt is false, contradiction
  },
  -- case 4: a = ff, b = tt, c = tt
  { exfalso, exact h1, -- rel ff tt is false, contradiction
  },
  -- case 5: a = tt, b = ff, c = ff
  { exfalso, exact h1, -- rel tt ff is false, contradiction
  },
  -- case 6: a = tt, b = ff, c = tt
  { exfalso, exact h1, -- rel tt ff is false, contradiction
  },
  -- case 7: a = tt, b = tt, c = ff
  { exfalso, exact h1, -- rel tt tt is false, contradiction
  },
  -- case 8: a = tt, b = tt, c = tt
  { exfalso, exact h1, -- rel tt tt is false, contradiction
  }
end
