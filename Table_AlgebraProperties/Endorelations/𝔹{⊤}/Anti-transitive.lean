import Mathlib.Data.Bool.Basic

-- Define the set B as the Bool type
def B := Bool

-- Define the antitransitive property
def antitransitive (R : B → B → Prop) : Prop :=
  ∀ (a b c : B), R a b → R b c → ¬ R a c

-- Example relation R on B
def R : B → B → Prop :=
  λ a b, match a, b with
  | true, true   => true  -- R(⊤, ⊤)
  | true, false  => false -- R(⊤, ⊥)
  | false, true  => false -- R(⊥, ⊤)
  | false, false => true  -- R(⊥, ⊥)
  end

-- Prove that R is antitransitive
theorem R_is_antitransitive : antitransitive R :=
  λ a b c hab hbc, 
  match a, b, c with
  | true, true, true   => false.elim (hbc) -- R(⊤, ⊤) and R(⊤, ⊤) implies R(⊤, ⊤)
  | true, true, false  => false.elim (hbc) -- R(⊤, ⊤) and R(⊤, ⊥) implies R(⊤, ⊥)
  | true, false, true  => false.elim (hab)  -- R(⊤, ⊥) does not hold
  | true, false, false  => false.elim (hab) -- R(⊤, ⊥) does not hold
  | false, true, true  => false.elim (hab)   -- R(⊥, ⊤) does not hold
  | false, true, false  => false.elim (hab)  -- R(⊥, ⊤) does not hold
  | false, false, true  => false.elim (hab)  -- R(⊥, ⊥) does not hold
  | false, false, false => false.elim (hbc)   -- R(⊥, ⊥) holds
  end
