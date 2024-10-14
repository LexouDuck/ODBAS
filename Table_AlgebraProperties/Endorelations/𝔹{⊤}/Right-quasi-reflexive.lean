import Mathlib.Data.Set.Basic
import Mathlib.Tactic.Basic

-- Define the elements of the Boolean set 𝔹 (⊤ and ⊥)
inductive BoolElem : Type
| top : BoolElem  -- ⊤
| bot : BoolElem  -- ⊥
deriving DecidableEq

-- Define a relation on the set 𝔹 as a predicate (i.e., endorelation on BoolElem)
def rel : BoolElem → BoolElem → Prop
| BoolElem.top, BoolElem.top => True    -- ⊤○⊤
| BoolElem.top, BoolElem.bot => True    -- ⊤○⊥
| BoolElem.bot, BoolElem.top => True    -- ⊥○⊤
| BoolElem.bot, BoolElem.bot => True    -- ⊥○⊥

-- Right-quasi-reflexive property: (a ○ b) ⇒ (b ○ b)
theorem right_quasi_reflexive {a b : BoolElem} (h : rel a b) : rel b b :=
  match b with
  | BoolElem.top => True.intro  -- ⊤○⊤ is true by definition
  | BoolElem.bot => True.intro  -- ⊥○⊥ is true by definition
