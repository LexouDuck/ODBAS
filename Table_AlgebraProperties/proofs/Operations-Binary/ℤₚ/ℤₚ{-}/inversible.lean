import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

def check_invertibility (p : Nat) (a b : ZMod p) := (a - b) - b = a - (b - b)

-- Negation of the proposition: is "invertible" as defined in the question
theorem zmod_not_invertible : ¬ ∀ (p : Nat) (a b : ZMod p), check_invertibility p a b := by
  push_neg
  use 3 -- Choose a specific modulus
  let a : ZMod 3 := 0
  let b : ZMod 3 := 1
  use a
  use b
  simp [check_invertibility]
  show 2 = 0 from by decide

-- Define the function to check for "invertibility" as described
def check_invertibility2 (p : Nat) (a b c : ZMod p) := (a - b) - c = a - (b - c)

-- Negation of the proposition: is "invertible" as defined in the question
theorem zmod_not_invertible2 : ¬ ∀ (p : Nat) (a b c : ZMod p), check_invertibility2 p a b c := by
  push_neg
  use 3 -- Choose a specific modulus
  let a : ZMod 3 := 0
  let b : ZMod 3 := 1
  let c : ZMod 3 := 1
  use a
  use b
  use c
  simp [check_invertibility2]
  show 2 = 1 from by decide
