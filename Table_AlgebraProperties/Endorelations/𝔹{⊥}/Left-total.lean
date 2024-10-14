import Mathlib.Data.Bool.Basic

-- Define the Boolean values
def B : Type := Bool

-- Define the relation {⊥}
def relation : B → B → Prop
| false, false => true  -- ⊥ relates to ⊥
| _, _ => false          -- All other pairs do not relate

-- Define the left-total property
def left_total (R : B → B → Prop) : Prop :=
∀ a : B, ∃ x : B, R a x

-- Prove that the relation is not left-total for ⊤
theorem not_left_total_top : ¬ left_total relation :=
begin
  unfold left_total,             
  intro h,                      -- Assume left_total holds for contradiction
  have : ∃ x : B, relation true x := h true,  -- Get the existential for true
  cases this with x hx,         -- Split to obtain x and the relation
  cases x,                      -- Consider cases for x: true or false
  { -- Case x = true
    exact hx,                   
  },
  { -- Case x = false
    exact false.elim hx,        
  }
end
