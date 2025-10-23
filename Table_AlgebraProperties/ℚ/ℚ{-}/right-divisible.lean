 import Mathlib.Data.Set.Basic
 import Mathlib.Tactic

 def right_divisible (x y : ℚ) : ℚ := x / y

 def property (S : Set ℚ) (op : ℚ → ℚ → ℚ) : Prop :=
 ∀ (a b c d : ℚ), a ∈ S → b ∈ S → c ∈ S → d ∈ S →
 ∀ (x y : ℚ), x ∈ S → y ∈ S → op a b ∈ S → op c d ∈ S

 example : ¬ property Set.univ right_divisible := by
  intro h
  have h0 : ∀ (a b c d : ℚ), a ∈ Set.univ → b ∈ Set.univ → c ∈ Set.univ → d ∈ Set.univ → ∀ (x y : ℚ), x ∈ Set.univ → y ∈ Set.univ → right_divisible a b ∈ Set.univ → right_divisible c d ∈ Set.univ := h Set.univ

  let a := 1.0
  let b := 0.0
  let c := 1.0
  let d := 1.0

  have h_contra : right_divisible a b = a / b := by rfl
  have h_contra2 : a / b = 1.0/0.0 := by
    rw [h_contra]
    rfl

  have h1 : ¬ property S' right_divisible := by
   intro h'
   have h'' : ∀ (a b c d : ℚ), a ∈ S' → b ∈ S' → c ∈ S' → d ∈ S' → ∀ (x y : ℚ), x ∈ S' → y ∈ S' → right_divisible a b ∈ S' → right_divisible c d ∈ S' := h'
   have h2 : a' ∈ Set.univ := by trivial
   have h3 : b' ∈ Set.univ := by trivial
   have h4 : c' ∈ Set.univ := by trivial
   have h5 : d' ∈ Set.univ := by trivial
   have h6 : right_divisible a' b' = 1 / 2 := by rfl
   --have h7 : right_divisible a' b' ∈ Set.univ := by trivial
   have h8 : (1 / 2) ∈ Set.univ := by trivial
   have h9 : right_divisible c' d' = 3 / 4 := by rfl
   have h10 : (3 / 4) ∈ Set.univ := by trivial

   -- If right_divisible a' b' ∈ S' then 1/2 ∈ S', or (1/2) = 1.0, which is false
   have h11 : right_divisible a' b' ∉ S' := by
    intro h12
    have h13 : right_divisible a' b' = 1 := h12
    have h14 : 1 / 2 = 1 := h13
    have h15 : (1/2 : ℚ) ≠ 1 := by norm_num
    exact h15 h14
