 import Mathlib.Data.Set.Basic
 import Mathlib.Tactic

 def left_divisible (x y : ℚ) : ℚ := y / x
 def property (S : Set ℚ) (op : ℚ → ℚ → ℚ) : Prop :=
 ∀ (a b c d : ℚ), a ∈ S → b ∈ S → c ∈ S → d ∈ S →
 ∀ (x y : ℚ), x ∈ S → y ∈ S → op a b ∈ S → op c d ∈ S

  intro h
  have h0 : ∀ (a b c d : ℚ), a ∈ Set.univ → b ∈ Set.univ → c ∈ Set.univ → d ∈ Set.univ → ∀ (x y : ℚ), x ∈ Set.univ → y ∈ Set.univ → left_divisible a b ∈ Set.univ → left_divisible c d ∈ Set.univ := h Set.univ

  let a := 0.0
  let b := 1.0
  let c := 1.0
  let d := 1.0

  left_divisible a b = b / a = 1/0 is undefined
  have h_contra : left_divisible a b = b / a := by rfl
  have h_contra2 : b / a = 1.0/0.0 := by
    rw [h_contra]
    rfl

  -- the property for only cases where left_divisible is well defined, the property can still fail
  let a' := 1.0
  let b' := 2.0
  let c' := 3.0
  let d' := 4.0

  -- left_divisible a' b' is in Set.univ but not in S, where S = {x ∈ Q : x = 1 }
  let S' : Set ℚ := { x : ℚ | x = 1.0 }

  -- prove that property fails for S' and left_divisible, for any a,b,c,d
  have h1 : ¬ property S' left_divisible := by
   intro h'
   have h'' : ∀ (a b c d : ℚ), a ∈ S' → b ∈ S' → c ∈ S' → d ∈ S' → ∀ (x y : ℚ), x ∈ S' → y ∈ S' → left_divisible a b ∈ S' → left_divisible c d ∈ S' := h'
   have h2 : a' ∈ Set.univ := by trivial
   have h3 : b' ∈ Set.univ := by trivial
   have h4 : c' ∈ Set.univ := by trivial
   have h5 : d' ∈ Set.univ := by trivial
   have h6 : left_divisible a' b' = 2 / 1 := by rfl
   --have h7 : left_divisible a' b' ∈ Set.univ := by trivial
   have h8 : (2 / 1) ∈ Set.univ := by trivial
   have h9 : left_divisible c' d' = 4 / 3 := by rfl
   have h10 : (4 / 3) ∈ Set.univ := by trivial

   -- If left_divisible a' b' ∈ S' then 2/1 ∈ S', or 2 = 1.0, which is false
   have h11 : left_divisible a' b' ∉ S' := by
    intro h12
    have h13 : left_divisible a' b' = 1 := h12
    have h14 : 2 / 1 = 1 := h13
    have h15 : (2/1 : ℚ) ≠ 1 := by norm_num
    exact h15 h14
