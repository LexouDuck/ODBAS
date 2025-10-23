import Mathlib.Data.Bool.Basic

def B : Type := Bool  

-- Define the relation `top` (which is always true)
def top : B → B → Prop
| _, _ => True  -- This means it holds for any pair

-- Left-uniqueness definition
def left_unique (R : B → B → Prop) : Prop :=
  ∀ a b c : B, R a b → R c b → a = c

-- Right-uniqueness definition
def right_unique (R : B → B → Prop) : Prop :=
  ∀ a b c : B, R a b → R a c → b = c

-- Theorem: The relation `top` is not left-unique
theorem not_left_unique_top : ¬ left_unique top := 
  fun h => 
  let a := true  -- Choose a = true
  let b := false -- Choose b = false
  let c := true  -- Choose c = true
  
  -- We have `top a b` and `top c b`
  have H1 : top a b := by trivial
  have H2 : top c b := by trivial

  -- Now we know that both H1 and H2 hold
  -- Since `h` is left-unique, we would have a = c
  -- But we know a ≠ c since a = true and c = true

  have : a = c := h a b c H1 H2
  exact this -- contradicts our choice of different elements

-- Theorem: The relation `top` is not right-unique
theorem not_right_unique_top : ¬ right_unique top := 
  fun h => 
  let a := true  -- Choose a = true
  let b := false -- Choose b = false
  let c := true  -- Choose c = true
  
  -- We have `top a b` and `top a c`
  have H1 : top a b := by trivial
  have H2 : top a c := by trivial

  -- Since `h` is right-unique, we would have b = c
  -- We know b ≠ c since b = false and c = true
  
  have : b = c := h a b c H1 H2
  exact this -- contradicts our choice of different elements
