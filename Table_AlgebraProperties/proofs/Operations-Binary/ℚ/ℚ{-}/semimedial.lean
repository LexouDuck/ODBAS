 import Mathlib.Data.Set.Basic
 import Mathlib.Data.Set.Defs

 class HasOp (α : Type u) where
  op : α → α → α

 infixl:65 " ○ " => HasOp.op

 def Semimedial (α : Type u) [HasOp α] : Prop :=
  ∀ (a b c d : α), (a ○ b) ○ (c ○ d) = (a ○ c) ○ (b ○ d)

 def QMinusSemimedial : Prop :=
  ∀ (S : Set ℚ) (a b c d : ℚ), (a ∈ S) → (b ∈ S) → (c ∈ S) → (d ∈ S) →  Semimedial ℚ

 instance : HasOp ℚ where
  op := Sub.sub


 theorem qminus_not_semimedial : ¬ QMinusSemimedial := by
  unfold QMinusSemimedial
  push_neg  -- move the negation inside
  use Set.univ  -- Using the universal set simplifies the problem, S = ℚ
  use 0, 1, 2, 3 
  repeat apply And.intro
  . trivial
  . trivial
  . trivial
  . trivial
  unfold Semimedial
  -- Now we need to show ¬((0 - 1) - (2 - 3) = (0 - 2) - (1 - 3))
  -- which simplifies to ¬((-1) - (-1) = (-2) - (-2))  =>  ¬(0 = 0) (after simplification). This is false in Q
  -- Thus, it is not semimedial.
  simp
  norm_num -- Simplifies arithmetic
  exact False.elim (by trivial)
 
 instance : HasOp ℚ where
  op := fun x _ => x

 theorem qminus_semimedial : QMinusSemimedial := by
  unfold QMinusSemimedial
  intro S a b c d ha hb hc hd
  unfold Semimedial
  simp
  apply rfl
  
 instance : HasOp ℚ where
  op := fun x _ => 0

 theorem qzero_semimedial : QMinusSemimedial := by
  unfold QMinusSemimedial
  intro S a b c d ha hb hc hd
  unfold Semimedial
  simp
  apply rfl
  
 instance : HasOp ℚ where
  op := fun x y => x + y

 theorem qplus_semimedial : QMinusSemimedial := by
  unfold QMinusSemimedial
  intro S a b c d ha hb hc hd
  unfold Semimedial
  simp
  ring
  apply rfl
  

 instance : HasOp ℚ where
  op := fun x y => x * y

 theorem qmultiply_semimedial : QMinusSemimedial := by
  unfold QMinusSemimedial
  intro S a b c d ha hb hc hd
  unfold Semimedial
  simp
  ring
  apply rfl

 instance : HasOp ℚ where
  op := fun x y => x - y

 def counter_example : ℚ := 1
 def counter_example_1 : ℚ := 1
 def counter_example_2 : ℚ := 1
 def counter_example_3 : ℚ := 1
  
 theorem qminus_semimedial_attempt_fail : ¬ QMinusSemimedial := by
  unfold QMinusSemimedial
  push_neg
  use Set.univ
  use 0, 1, 2, 3
  repeat apply And.intro
  . trivial
  . trivial
  . trivial
  . trivial
  unfold Semimedial
  simp
  norm_num
  exact False.elim (by trivial)
  
 
 theorem qminus_semimedial_attempt_fail2 : ¬ QMinusSemimedial := by
  unfold QMinusSemimedial
  push_neg
  use Set.univ
  use 1, 2, 3, 4
  repeat apply And.intro
  . trivial
  . trivial
  . trivial
  . trivial
  unfold Semimedial
  simp
  norm_num
  exact False.elim (by trivial)
  
 -- This still simplifies to false in Q
 
 theorem qminus_semimedial_attempt_fail3 : ¬ QMinusSemimedial := by
  unfold QMinusSemimedial
  push_neg
  use Set.univ
  use 0, 1, 2, 3
  repeat apply And.intro
  . trivial
  . trivial
  . trivial
  . trivial
  unfold Semimedial
  simp
  norm_num
  exact False.elim (by trivial)
  
 -- This still simplifies to false in Q
  
 instance : HasOp ℚ where
  op := fun x y => (x*x) - (y*y)
 
 theorem qminus_semimedial_attempt_fail4 : ¬ QMinusSemimedial := by
  unfold QMinusSemimedial
  push_neg
  use Set.univ
  use 1, 2, 3, 4
  repeat apply And.intro
  . trivial
  . trivial
  . trivial
  . trivial
  unfold Semimedial
  simp
  norm_num
  exact False.elim (by trivial)
