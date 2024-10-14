import Mathlib.Data.Bool.Basic

def B : Set Bool := { false, true }

-- Define the relation { ⊥ }
def rel : Bool → Bool → Prop
| false, false => true   -- ⊥ is related to ⊥
| _, _ => false           -- No other relations

-- Right-Quasi-Reflexivity: (a ○ b) ⇒ (b ○ b)
theorem right_quasi_reflexive : ∀ (a b : Bool), rel a b → rel b b :=
begin
  intros a b h,
  -- Case analysis on b
  cases b,
  { -- Case b = false (⊥)
    -- Since a can only be false, rel b b holds
    exact rfl,  -- rel false false holds
  },
  { -- Case b = true (⊤)
    -- rel a b cannot hold if b is true, since the only relation is false
    exfalso,
    exact h,  -- This leads to a contradiction since h is false
  },
end
