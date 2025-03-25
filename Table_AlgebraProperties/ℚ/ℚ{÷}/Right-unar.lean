import Mathlib.Data.Rat.Basic

 def div_op (a b : ℚ) : ℚ := a / b


 example : ¬((a / b) / b = a / (b / b)) := by
   intros h
   -- Choose concrete values for a and b that make the equality false.
   let a := 1
   let b := 2
   let h' : ((a / b) / b) = a / (b / b) := Eq.subst h rfl
   -- Show that this leads to a contradiction.
   have : (1 / 2) / 2 = 1 / (2 / 2) := Eq.subst h' rfl
   have h1 : (1 / 2) / 2 = 1 / 4 := by simp
   have h2 : 1 / (2 / 2) = 1 := by simp
   have h3 : 1 / 4 = 1 := Eq.trans (Eq.symm h1) h2
   have h4 : 1 / 4 ≠ 1 := by decide
   exact h4 h3

 -- Prove that (a / b) / c = a / (b / c) is false in general
 example : ¬((a / b) / c = a / (b / c)) := by
   intros h
   -- Choose concrete values for a, b, and c that make the equality false.
   let a := 1
   let b := 2
   let c := 3
   let h' : ((a / b) / c) = a / (b / c) := Eq.subst h rfl
   -- Show that this leads to a contradiction.
   have : (1 / 2) / 3 = 1 / (2 / 3) := Eq.subst h' rfl
   have h1 : (1 / 2) / 3 = 1 / 6 := by simp
   have h2 : 1 / (2 / 3) = 3 / 2 := by simp
   have h3 : 1 / 6 = 3 / 2 := Eq.trans (Eq.symm h1) h2
   have h4 : 1 / 6 ≠ 3 / 2 := by decide
   exact h4 h3
