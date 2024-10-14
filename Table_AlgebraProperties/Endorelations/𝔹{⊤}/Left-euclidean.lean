import Mathlib.Data.Bool.Basic

-- Define the relation R: (b, a) is related if both are true
def R (a b : Bool) : Prop := a = true ∧ b = true

-- The left-euclidean property: (b ○ a) ∧ (c ○ a) → (b ○ c)
def left_euclidean (b c a : Bool) : Prop :=
  R b a ∧ R c a → R b c

-- Proving the left-euclidean property for the relation R on Bool
theorem left_euclidean_proof (b c a : Bool) : left_euclidean b c a :=
  -- Introduce the assumption
  fun h =>
  let ⟨hb, ha⟩ := h in  -- Destruct the assumption into hb and ha
  let ⟨hb1, hb2⟩ := hb in  -- Destructure R b a
  let ⟨ha1, ha2⟩ := ha in  -- Destructure R c a
  -- Construct R b c
  ⟨hb1, ha1⟩  -- Return the result that b and c are both true
