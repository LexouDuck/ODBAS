import Mathlib.Data.Bool.Basic

-- Define the Boolean set 𝔹 as `Bool`, which has two values: `true` and `false`.
def 𝔹 := Bool

-- Define an arbitrary relation ○ on 𝔹. For simplicity, we use the identity relation first.
def rel (a b : 𝔹) : Prop := a = b

-- Prove left-quasi-reflexivity: (a ○ b) ⇒ (a ○ a) for 𝔹 and relation `rel`.
theorem left_quasi_reflexive (a b : 𝔹) : rel a b → rel a a :=
  by
    intro h
    -- Since rel a b means a = b, we can use this to prove a = a.
    rw [h]
    -- Reflexivity holds by definition.
    exact rfl
